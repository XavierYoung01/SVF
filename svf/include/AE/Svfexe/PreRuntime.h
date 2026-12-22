//===- PreRuntime.h -- Pre-scheduled parallel runtime for the AE engine ---===//
//
// Each list of WTO components (a function body or one iteration of a loop
// body) runs as a task DAG whose edges are fixed before the fixpoint
// (parallel-dep-20261207, Room #1577). A task starts when every predecessor
// has finished; a finishing task runs one ready successor itself and queues
// the rest (path-based chaining, after Pikos). A thread that waits for a
// nested DAG runs queued tasks meanwhile. There is no speculation, no
// journaling and no commit: correctness rests on the DAG ordering every pair
// of components whose read and write sets meet.
//
// Engine growth (new PAG fields, memory-layout cells) runs exclusively: every
// running task holds the engine lock shared and a growth takes it exclusively.
//
//===----------------------------------------------------------------------===//

#ifndef SVF_AE_PRE_RUNTIME_H
#define SVF_AE_PRE_RUNTIME_H

#include <chrono>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <mutex>
#include <vector>

namespace SVF
{
namespace pre
{

/// Worker count from AE_PRE_THREADS (0 or unset: the runtime is off).
unsigned threads();
/// True while the parallel phase runs (on every thread).
bool inPhase();

/// A DAG over tasks 0..n-1; every edge goes from a lower to a higher index.
struct Dag
{
    std::uint32_t n = 0;
    std::vector<std::vector<std::uint32_t>> succ;
    std::vector<std::uint32_t> indeg;
    std::uint64_t edges = 0;
    // AE_PRE_SPAN only: the DAG if each activation had its own callee states.
    // succLocal: conflicts outside the callees (also the whole DAG of c-full);
    // succStart: waits for another call site's merge only (c-v22, start edges).
    std::vector<std::vector<std::uint32_t>> succLocal, succStart;
};

/// Start the worker pool and enter the phase; the calling thread is one of
/// the threads.
void beginPhase();
void endPhase();

/// Run every task of dag, each exactly once, after its predecessors.
/// Returns when all have finished; the calling thread runs tasks meanwhile.
void run(const Dag& dag, const std::function<void(std::uint32_t)>& body);

/// In-flight memo wait (Boss #7644): called inside a task, returns once done() holds. Meanwhile the thread runs
/// ready tasks of the DAG whose task it is in (as a thread waiting in run() runs its own DAG's tasks), and sleeps
/// only when none is ready, until the next push or wake(). Its shared engine holds are released while it waits.
/// At most AE_INFLIGHT_NEST (default 4) such waits help on one thread at a time; deeper ones only sleep.
struct WaitResult
{
    std::uint64_t helped = 0; // tasks run while waiting
    std::uint64_t sleeps = 0; // times it found nothing to run and slept
    bool nestCapped = false;  // too deep: it did not help
    double slept = 0;         // seconds asleep (Boss #7670)
    double sleptReady = 0;    // of which other DAGs had queued tasks when the sleep began
    double waited = 0;        // seconds from the call to done()
};
WaitResult waitFor(const std::function<bool()>& done);
/// AE_PRE_LOCKPROF=1 (print-only, Boss #7735): locks `m` and, when it was held by another thread, counts the wait
/// and its seconds under `kind` (0: the runtime's queue mutex, 1: the exact memo's mutex). Reacquisitions inside
/// condition-variable waits are not counted.
void profLock(std::mutex& m, int kind);
/// After a condition some waitFor tests may have become true.
void wake();

/// Engine growth: run fn with every other task stopped at a task boundary.
/// Outside the phase fn runs directly.
void exclusive(const std::function<void()>& fn);
/// As above, but once this thread holds the growth mutex it first evaluates
/// needed; when that returns false, fn is skipped together with the drain of
/// the other threads. needed must test exactly the condition under which fn
/// does anything (Room #5288).
void exclusive(const std::function<bool()>& needed, const std::function<void()>& fn);
/// True when the current thread holds the engine lock exclusively.
bool inExclusive();

void printStats();

/// AE_PRE_LOOPSPAN (with AE_PRE_SPAN, one thread; diagnostic, Boss #7670): per loop, the span of each pass's DAG
/// and its critical path, and a whole-run span in which every loop pass's DAG has no edges (all_passes_free).
bool loopSpanOn();
/// The next run() on this thread is one loop pass (its DAG counts as edge-free in all_passes_free).
void markLoopPass();
/// The DAG this thread's last run() finished: wall, longest path, the longest single task, each task's span and
/// the tasks on the longest path (first to last). Filled only under loopSpanOn().
struct DagSpan
{
    double wall = 0, span = 0, maxTask = 0;
    std::uint64_t seq = 0; // runs recorded on this thread so far
    std::vector<double> task;
    std::vector<std::uint32_t> critical;
};
const DagSpan& lastDagSpan();

/// AE_PRE_ACCESS_CHECK (Boss #6413, RUNTIME-REVIEW.md condition 1): every access to a node table (NodeSlots.h) during
/// the phase must lie in the running task's declared sets; a miss aborts (=count: count and print the first 50).
/// `frame`: the slot sits in an activation frame. Set before the phase; one load per access when off.
extern bool accessOn;
void accessSlow(std::size_t node, bool write, bool frame);
inline void access(std::size_t node, bool write, bool frame)
{
    if (accessOn)
        accessSlow(node, write, frame);
}
/// The running task's sets (pointers stay valid for the task). rep: the component's node (head or singleton).
void accessPush(const void* reads, const void* writes, std::size_t rep);
void accessPop();

/// Boss #6449 (owner principle): under -ae-dep-order every object and its static memory cell are registered before
/// the analysis; afterwards the layout and the static-cell table are read-only. A growth after the freeze is counted
/// and, under AE_DEP_STRICT, aborts. `table` names the table, `id` the object.
extern bool tablesFrozen;
void grewAfterFreeze(const char* table, std::size_t id);
std::uint64_t grewAfterFreezeCount();

/// AE_PRE_SPAN: a clock reading (0 when off) and time inside the current task
/// that could be split across threads (large memory merges, route b).
/// AE_PRE_KINDS (diagnostic, Boss #6618): schedule edges by conflict kind, and phase time by component kind.
inline std::uint64_t kindEdges = 0, kindRaw = 0, kindWar = 0, kindWaw = 0, kindKey = 0, kindStorageOnly = 0,
                     kindKeyOnly = 0, kindClosureOnly = 0, kindClosureRaw = 0, kindCallEnd = 0, kindLoopEnd = 0;
struct KindTime
{
    double stmt = 0, call = 0, loop = 0, inLoops = 0;
};
inline KindTime kindTime;
struct KindFrame
{
    double start = 0, children = 0;
    int kind = 0; // 0 statement, 1 call, 2 loop
    bool inLoop = false;
};
inline thread_local std::vector<KindFrame> kindStack;
inline bool kindsOn()
{
    static const bool on = std::getenv("AE_PRE_KINDS") != nullptr;
    return on;
}
inline double kindNow()
{
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
/// One task's timing frame (meaningful at one thread): exclusive time by kind, and the inclusive time of outermost
/// loop tasks.
struct KindScope
{
    bool on;
    explicit KindScope(int kind) : on(kindsOn())
    {
        if (!on)
            return;
        const bool inLoop = !kindStack.empty() && (kindStack.back().inLoop || kindStack.back().kind == 2);
        kindStack.push_back(KindFrame{kindNow(), 0, kind, inLoop});
    }
    ~KindScope()
    {
        if (!on)
            return;
        const KindFrame frame = kindStack.back();
        kindStack.pop_back();
        const double inclusive = kindNow() - frame.start;
        const double exclusive = inclusive - frame.children;
        (frame.kind == 0 ? kindTime.stmt : frame.kind == 1 ? kindTime.call : kindTime.loop) += exclusive;
        if (frame.kind == 2 && !frame.inLoop)
            kindTime.inLoops += inclusive;
        if (!kindStack.empty())
            kindStack.back().children += inclusive;
    }
};
double spanClock();
void addSplittable(double seconds);

} // namespace pre
} // namespace SVF

#endif
