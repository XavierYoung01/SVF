//===- PreRuntime.cpp -- Pre-scheduled parallel runtime for the AE engine -===//

#include "AE/Svfexe/PreRuntime.h"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <memory>
#include <mutex>
#include <random>
#include <thread>

namespace SVF
{
namespace pre
{
namespace
{
struct GraphRun
{
    const Dag* dag = nullptr;
    const std::function<void(std::uint32_t)>* body = nullptr;
    std::unique_ptr<std::atomic<std::uint32_t>[]> pending;
    std::atomic<std::uint32_t> remaining{0};
    // AE_PRE_SPAN: each task's span (seconds) as built, with private callee
    // states keeping v2.2's entry join (c-v22), and fully private (c-full).
    std::vector<double> span, spanSite, spanLocal;
    // The same with large merges split over unbounded threads (route b).
    std::vector<double> spanB, spanSiteB;
    // AE_PRE_LOOPSPAN: the same with every loop pass's DAG edge-free.
    std::vector<double> spanFree;
    // Own-DAG waiting (below): items of this DAG in the ready deque, the
    // DAG's completion, and the condition its waiting thread sleeps on. All
    // three are read and written under Runtime::mutex only.
    std::uint32_t queued = 0;
    bool done = false;
    std::condition_variable cv;
};

// Own-DAG waiting (Boss #5469; on unless AE_PRE_WAIT_OWN=0): a thread waiting
// in run() for its DAG runs only that DAG's tasks and sleeps on the DAG's own
// condition while none is ready, so it resumes its caller as soon as the DAG
// is done. Free workers still take any task. Only which thread runs a task
// changes; the DAG order and every task's work are the same.
// AE_PRE_WAIT_OWN=0 restores v1.7's waiting (the waiter runs any ready task).
bool ownWait()
{
    static const bool on = [] {
        const char* value = std::getenv("AE_PRE_WAIT_OWN");
        return value == nullptr || value[0] != '0';
    }();
    return on;
}

// AE_PRE_SPAN (meaningful at one thread): a task's span is its own time
// outside nested DAGs plus the spans of the nested DAGs it ran; a DAG's span
// is its longest path weighted by task spans.
struct SpanFrame
{
    double nestedWall = 0;
    double nestedSpan = 0, nestedSite = 0, nestedLocal = 0;
    double nestedSpanB = 0, nestedSiteB = 0;
    double splittable = 0; // own time in large merges
    double nestedFree = 0;  // AE_PRE_LOOPSPAN: nested spans with every loop pass edge-free
};
thread_local SpanFrame* tlsSpanFrame = nullptr;
bool spanOn()
{
    static const bool on = std::getenv("AE_PRE_SPAN") != nullptr;
    return on;
}
double now()
{
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
double rootWall = 0, rootSpan = 0, rootSite = 0, rootLocal = 0, rootSpanB = 0, rootSiteB = 0, rootSplittable = 0;
double rootOwnSplittable = 0; // splittable time outside any task
double rootFree = 0;          // AE_PRE_LOOPSPAN: root span with every loop pass edge-free
thread_local bool tlsLoopPassNext = false;
thread_local DagSpan tlsLastDag;

struct Item
{
    GraphRun* graph;
    std::uint32_t index;
};

struct Runtime
{
    unsigned threads = 0;
    std::atomic<bool> phase{false};
    std::atomic<bool> stop{false};
    std::mutex mutex;
    std::condition_variable cv;
    std::deque<Item> ready;
    std::vector<std::thread> workers;
    // Engine gate: a thread inside a task raises its own flag; a growth
    // announces itself (growthPending), then waits until every flag is down.
    struct alignas(64) Flag
    {
        std::atomic<int> held{0};
    };
    std::unique_ptr<Flag[]> flags;
    std::mutex growthMutex;
    std::atomic<int> growthPending{0};
    std::atomic<std::uint64_t> tasks{0}, dags{0}, edges{0}, growths{0}, gateSkips{0}, steals{0}, pushes{0};
    // In-flight memo waits (waitFor): threads asleep in one, woken by every push and by wake().
    std::condition_variable waitCv;
    int waiters = 0; // under mutex
    // AE_PRE_SPARE (Boss #7697 item 2, #7714): at most `threads` threads run at once. A thread parked in a wait
    // (own-DAG or in-flight) gives up its running slot, and a spare worker is started only to take that slot while
    // tasks are queued and no worker is free. A woken parked thread takes a slot back before it runs again; workers
    // leave free slots to it first. All under mutex; flagCount bounds the threads that may exist.
    int running = 0;            // threads running (not parked, not waiting for work)
    int idleWorkers = 0;        // workers waiting in workerMain
    int slotWaiters = 0;        // woken parked threads waiting for a slot
    std::atomic<int> slotWaitersHint{0};
    std::condition_variable slotCv;
    unsigned flagCount = 0;
    std::atomic<unsigned> spawned{0}; // threads created in the phase (workers and spares; the caller excluded)
    int peakRunning = 0;
    // Running threads integrated over the phase (print-only): runningArea / phase wall = average running threads.
    double runningArea = 0, runningSince = 0, phaseStart = 0, phaseWall = 0;
    std::uint64_t spares = 0, parks = 0, slotWaits = 0, spareCapHits = 0;
    double slotWaitSeconds = 0;

    Runtime()
    {
        if (const char* value = std::getenv("AE_PRE_THREADS"))
            threads = static_cast<unsigned>(std::strtoul(value, nullptr, 10));
    }
};

Runtime& rt()
{
    static Runtime runtime;
    return runtime;
}

thread_local int tlsShared = 0;
thread_local int tlsExclusive = 0;
thread_local unsigned tlsIndex = 0;
thread_local GraphRun* tlsGraph = nullptr; // the DAG whose task this thread is running (execute)
thread_local int tlsWaitNest = 0;          // waitFor calls helping on this thread

// AE_PRE_IDLE (print-only): where threads sleep. Own-DAG waits in run() (owner asleep while its DAG's tasks run
// elsewhere), split by whether other DAGs had ready tasks at sleep start; free workers asleep on an empty queue.
bool idleOn()
{
    static const bool on = std::getenv("AE_PRE_IDLE") != nullptr;
    return on;
}
std::atomic<std::uint64_t> idleOwnNs{0}, idleOwnReadyNs{0}, idleOwnSleeps{0}, idleWorkerNs{0}, idleOwnForeignNs{0};
std::uint64_t nsSince(std::chrono::steady_clock::time_point start)
{
    return static_cast<std::uint64_t>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start).count());
}

// AE_PRE_LOCKPROF=1 (print-only, Boss #7735): waits for the queue and memo mutexes, and thread starts.
bool lockProfOn()
{
    static const bool on = [] {
        const char* value = std::getenv("AE_PRE_LOCKPROF");
        return value && value[0] == '1';
    }();
    return on;
}
namespace lockProf
{
std::atomic<std::uint64_t> blocked[2] = {{0}, {0}}, blockedNs[2] = {{0}, {0}}, spawnNs{0};
}

bool spareOn()
{
    static const bool on = [] {
        const char* value = std::getenv("AE_PRE_SPARE");
        return value && value[0] == '1' && ownWait();
    }();
    return on;
}
// Running-slot counting: with spares, or for the AE_PRE_IDLE peak (print-only).
bool countOn()
{
    return spareOn() || idleOn();
}
constexpr unsigned spareCap = 1024;
thread_local bool tlsWorker = false; // a worker or spare thread (workerMain)
thread_local int tlsExecDepth = 0;   // execute() frames on this thread

void workerMain(unsigned index);
bool budgetLocked(const Runtime& r)
{
    return !spareOn() || r.running + r.slotWaiters < static_cast<int>(r.threads);
}
double steadyNow()
{
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
// Every change of r.running goes through here (under mutex).
void addRunningLocked(Runtime& r, int delta)
{
    const double at = steadyNow();
    r.runningArea += r.running * (at - r.runningSince);
    r.runningSince = at;
    r.running += delta;
    if (r.running > r.peakRunning)
        r.peakRunning = r.running;
}
// A spare replaces a parked thread: only while tasks are queued, no worker waits for work and a slot is free.
void spawnLocked(Runtime& r)
{
    if (!spareOn() || r.ready.empty() || r.idleWorkers > 0 || !budgetLocked(r))
        return;
    const unsigned index = r.spawned.load(std::memory_order_relaxed) + 1;
    if (index >= r.flagCount)
    {
        ++r.spareCapHits;
        return;
    }
    r.spawned.store(index, std::memory_order_seq_cst);
    ++r.spares;
    ++r.idleWorkers; // counted as waiting for work until it runs, so one park starts one spare
    const auto spawnStart = lockProfOn() ? std::chrono::steady_clock::now() : std::chrono::steady_clock::time_point{};
    r.workers.emplace_back(workerMain, index);
    if (lockProfOn())
        lockProf::spawnNs += static_cast<std::uint64_t>(std::chrono::duration_cast<std::chrono::nanoseconds>(
                                 std::chrono::steady_clock::now() - spawnStart).count());
}
// The calling thread parks: its slot goes to a free worker or a new spare.
void parkLocked(Runtime& r)
{
    if (!countOn())
        return;
    addRunningLocked(r, -1);
    ++r.parks;
    if (r.slotWaiters > 0)
        r.slotCv.notify_one();
    else
        r.cv.notify_one();
    spawnLocked(r);
}
// A woken parked thread takes a slot back, waiting for one if every slot is in use.
void unparkLocked(Runtime& r, std::unique_lock<std::mutex>& lock)
{
    if (!countOn())
        return;
    if (spareOn() && r.running >= static_cast<int>(r.threads))
    {
        ++r.slotWaiters;
        r.slotWaitersHint.fetch_add(1, std::memory_order_relaxed);
        ++r.slotWaits;
        const auto start = std::chrono::steady_clock::now();
        r.slotCv.wait(lock, [&] { return r.running < static_cast<int>(r.threads); });
        r.slotWaitSeconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        --r.slotWaiters;
        r.slotWaitersHint.fetch_sub(1, std::memory_order_relaxed);
    }
    addRunningLocked(r, +1);
}

void acquireShared()
{
    if (tlsShared++ > 0)
        return;
    Runtime& r = rt();
    std::atomic<int>& held = r.flags[tlsIndex].held;
    for (;;)
    {
        while (r.growthPending.load(std::memory_order_acquire) != 0)
            std::this_thread::yield();
        held.store(1, std::memory_order_seq_cst);
        if (r.growthPending.load(std::memory_order_seq_cst) == 0)
            return;
        held.store(0, std::memory_order_release);
    }
}

void releaseShared()
{
    if (--tlsShared > 0)
        return;
    rt().flags[tlsIndex].held.store(0, std::memory_order_release);
}

void push(GraphRun* graph, std::uint32_t index)
{
    Runtime& r = rt();
    if (ownWait())
    {
        // The DAG is alive here: this item is one of its unfinished tasks, so
        // its waiter can't have returned.
        profLock(r.mutex, 0);
        std::lock_guard<std::mutex> lock(r.mutex, std::adopt_lock);
        r.ready.push_back(Item{graph, index});
        ++graph->queued;
        graph->cv.notify_one(); // the DAG's own waiter, if asleep
        r.cv.notify_one();      // a free worker (only workers sleep on r.cv)
        if (r.waiters > 0)
            r.waitCv.notify_all(); // in-flight waiters helping this DAG
        spawnLocked(r);         // AE_PRE_SPARE: a parked thread's slot is free and no worker waits
        r.pushes.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    {
        profLock(r.mutex, 0);
        std::lock_guard<std::mutex> lock(r.mutex, std::adopt_lock);
        r.ready.push_back(Item{graph, index});
    }
    r.pushes.fetch_add(1, std::memory_order_relaxed);
    r.cv.notify_one();
}

// Own-DAG waiting: take the most recently pushed item of graph. The caller
// holds r.mutex and has seen graph->queued > 0.
Item popOwnLocked(GraphRun* graph)
{
    Runtime& r = rt();
    for (std::size_t k = r.ready.size(); k-- > 0;)
        if (r.ready[k].graph == graph)
        {
            Item item = r.ready[k];
            r.ready.erase(r.ready.begin() + static_cast<std::ptrdiff_t>(k));
            --graph->queued;
            return item;
        }
    std::abort(); // queued > 0 promised an item of graph
}

// AE_PRE_SHUFFLE=<seed> (test): pick ready tasks and released successors at
// random, so one thread runs a seeded random topological order of each DAG.
unsigned long shuffleSeed()
{
    static const unsigned long seed = std::getenv("AE_PRE_SHUFFLE") ? std::strtoul(std::getenv("AE_PRE_SHUFFLE"), nullptr, 10) : 0;
    return seed;
}
std::minstd_rand& shuffleRandom()
{
    thread_local std::minstd_rand random(static_cast<unsigned>(shuffleSeed()) ^ (tlsIndex * 7919u));
    return random;
}

bool tryPop(Item& item)
{
    Runtime& r = rt();
    profLock(r.mutex, 0);
    std::lock_guard<std::mutex> lock(r.mutex, std::adopt_lock);
    if (r.ready.empty())
        return false;
    if (shuffleSeed())
    {
        // Only among the innermost graph's items (the trailing run): an outer
        // task would otherwise run inside a nested activation, whose overlay
        // chain and activation stack are this thread's.
        std::size_t run = 1;
        while (run < r.ready.size() && r.ready[r.ready.size() - 1 - run].graph == r.ready.back().graph)
            ++run;
        std::swap(r.ready[r.ready.size() - 1 - shuffleRandom()() % run], r.ready.back());
    }
    item = r.ready.back();
    r.ready.pop_back();
    return true;
}

/// Run task index and then, along the path, one released successor at a time.
void execute(GraphRun* graph, std::uint32_t index)
{
    Runtime& r = rt();
    struct GraphScope
    {
        GraphRun* saved;
        explicit GraphScope(GraphRun* graph) : saved(tlsGraph) { tlsGraph = graph; ++tlsExecDepth; }
        ~GraphScope() { tlsGraph = saved; --tlsExecDepth; }
    } graphScope(graph);
    for (;;)
    {
        // AE_PRE_STRESS=<max µs>: a random delay before each task (E6).
        static const long stress = std::getenv("AE_PRE_STRESS") ? std::atol(std::getenv("AE_PRE_STRESS")) : 0;
        if (stress > 0)
        {
            thread_local std::minstd_rand random(static_cast<unsigned>(
                std::chrono::steady_clock::now().time_since_epoch().count()) ^ tlsIndex);
            std::this_thread::sleep_for(std::chrono::microseconds(random() % (stress + 1)));
        }
        acquireShared();
        if (spanOn())
        {
            SpanFrame frame;
            SpanFrame* saved = tlsSpanFrame;
            tlsSpanFrame = &frame;
            const double start = now();
            (*graph->body)(index);
            const double wall = now() - start;
            tlsSpanFrame = saved;
            const double own = wall - frame.nestedWall;
            graph->span[index] = own + frame.nestedSpan;
            graph->spanSite[index] = own + frame.nestedSite;
            graph->spanLocal[index] = own + frame.nestedLocal;
            graph->spanB[index] = own - frame.splittable + frame.nestedSpanB;
            graph->spanSiteB[index] = own - frame.splittable + frame.nestedSiteB;
            if (loopSpanOn())
                graph->spanFree[index] = own + frame.nestedFree;
            rootSplittable += frame.splittable;
        }
        else
            (*graph->body)(index);
        releaseShared();
        r.tasks.fetch_add(1, std::memory_order_relaxed);
        std::uint32_t next = UINT32_MAX;
        if (shuffleSeed())
        {
            std::vector<std::uint32_t> released;
            for (std::uint32_t successor : graph->dag->succ[index])
                if (graph->pending[successor].fetch_sub(1, std::memory_order_acq_rel) == 1)
                    released.push_back(successor);
            std::shuffle(released.begin(), released.end(), shuffleRandom());
            for (std::uint32_t successor : released)
                if (next == UINT32_MAX && shuffleRandom()() % 2 == 0)
                    next = successor;
                else
                    push(graph, successor);
        }
        else
        for (std::uint32_t successor : graph->dag->succ[index])
            if (graph->pending[successor].fetch_sub(1, std::memory_order_acq_rel) == 1)
            {
                if (next == UINT32_MAX)
                    next = successor;
                else
                    push(graph, successor);
            }
        if (next == UINT32_MAX)
        {
            if (graph->remaining.fetch_sub(1, std::memory_order_acq_rel) == 1)
            {
                profLock(r.mutex, 0);
                std::lock_guard<std::mutex> lock(r.mutex, std::adopt_lock);
                if (ownWait())
                {
                    // The waiter returns only after seeing done under the
                    // mutex, so graph stays alive until this block ends.
                    graph->done = true;
                    graph->cv.notify_all();
                }
                else
                    r.cv.notify_all();
            }
            return;
        }
        graph->remaining.fetch_sub(1, std::memory_order_acq_rel);
        // AE_PRE_SPARE: a worker between two tasks of its chain leaves its slot to a woken parked thread.
        if (tlsWorker && tlsExecDepth == 1 && r.slotWaitersHint.load(std::memory_order_relaxed) > 0)
        {
            push(graph, next);
            return;
        }
        index = next;
    }
}

void workerMain(unsigned index)
{
    tlsIndex = index;
    tlsWorker = true;
    Runtime& r = rt();
    bool spare = index >= r.threads; // a spare starts counted as waiting (spawnLocked)
    for (;;)
    {
        Item item;
        {
            profLock(r.mutex, 0);
            std::unique_lock<std::mutex> lock(r.mutex, std::adopt_lock);
            if (!spare)
                ++r.idleWorkers;
            spare = false;
            const auto canTake = [&] { return r.stop.load() || (!r.ready.empty() && budgetLocked(r)); };
            if (idleOn() && !canTake())
            {
                const auto start = std::chrono::steady_clock::now();
                r.cv.wait(lock, canTake);
                idleWorkerNs.fetch_add(nsSince(start), std::memory_order_relaxed);
            }
            else
            r.cv.wait(lock, canTake);
            --r.idleWorkers;
            if (r.stop.load() && r.ready.empty())
                return;
            item = r.ready.back();
            r.ready.pop_back();
            if (ownWait())
                --item.graph->queued;
            if (countOn())
                addRunningLocked(r, +1);
        }
        r.steals.fetch_add(1, std::memory_order_relaxed);
        execute(item.graph, item.index);
        if (countOn())
        {
            profLock(r.mutex, 0);
            std::lock_guard<std::mutex> lock(r.mutex, std::adopt_lock);
            addRunningLocked(r, -1);
            if (r.slotWaiters > 0)
                r.slotCv.notify_one();
        }
    }
}
} // namespace

unsigned threads()
{
    return rt().threads;
}

bool inPhase()
{
    return rt().phase.load(std::memory_order_relaxed);
}

void beginPhase()
{
    Runtime& r = rt();
    if (r.threads == 0 || r.phase)
        return;
    r.stop = false;
    r.flagCount = r.threads + (spareOn() ? spareCap : 0);
    r.flags.reset(new Runtime::Flag[r.flagCount]);
    tlsIndex = 0;
    {
        profLock(r.mutex, 0);
        std::lock_guard<std::mutex> lock(r.mutex, std::adopt_lock);
        r.running = 1; // the calling thread runs the root
        r.peakRunning = 1;
        r.phaseStart = r.runningSince = steadyNow();
        r.runningArea = 0;
        r.spawned.store(r.threads - 1, std::memory_order_seq_cst);
    }
    for (unsigned i = 1; i < r.threads; ++i)
        r.workers.emplace_back(workerMain, i);
    r.phase = true;
    acquireShared(); // the calling thread runs the root
}

void endPhase()
{
    Runtime& r = rt();
    if (!r.phase)
        return;
    releaseShared();
    std::vector<std::thread> workers;
    {
        profLock(r.mutex, 0);
        std::lock_guard<std::mutex> lock(r.mutex, std::adopt_lock);
        r.stop = true;
        r.cv.notify_all();
        r.slotCv.notify_all();
        addRunningLocked(r, 0);
        r.phaseWall = r.runningSince - r.phaseStart;
        workers.swap(r.workers); // no task is left, so no spare starts after this
    }
    for (std::thread& worker : workers)
        worker.join();
    r.phase = false;
}

void run(const Dag& dag, const std::function<void(std::uint32_t)>& body)
{
    const bool loopPass = tlsLoopPassNext;
    tlsLoopPassNext = false;
    if (dag.n == 0)
        return;
    Runtime& r = rt();
    r.dags.fetch_add(1, std::memory_order_relaxed);
    r.edges.fetch_add(dag.edges, std::memory_order_relaxed);
    GraphRun graph;
    graph.dag = &dag;
    graph.body = &body;
    graph.pending.reset(new std::atomic<std::uint32_t>[dag.n]);
    for (std::uint32_t i = 0; i < dag.n; ++i)
        graph.pending[i].store(dag.indeg[i], std::memory_order_relaxed);
    graph.remaining.store(dag.n, std::memory_order_relaxed);
    const double runStart = spanOn() ? now() : 0;
    if (spanOn())
    {
        graph.span.assign(dag.n, 0);
        graph.spanSite.assign(dag.n, 0);
        graph.spanLocal.assign(dag.n, 0);
        graph.spanB.assign(dag.n, 0);
        graph.spanSiteB.assign(dag.n, 0);
        if (loopSpanOn())
            graph.spanFree.assign(dag.n, 0);
    }

    const int held = tlsShared;
    for (int i = 0; i < held; ++i)
        releaseShared();
    std::uint32_t first = UINT32_MAX;
    for (std::uint32_t i = 0; i < dag.n; ++i)
        if (dag.indeg[i] == 0)
        {
            if (first == UINT32_MAX)
                first = i;
            else
                push(&graph, i);
        }
    execute(&graph, first);
    // Own-DAG waiting: run only this DAG's tasks until it is done. The shared
    // holds stay released (above), so a growth never waits for this thread.
    // Progress: every queued item of this DAG can be taken by this thread or
    // a free worker, and each push wakes both; a task of it running on another
    // thread finishes after its own nested DAGs, whose depth is finite.
    while (ownWait())
    {
        Item item;
        {
            profLock(r.mutex, 0);
            std::unique_lock<std::mutex> lock(r.mutex, std::adopt_lock);
            if (!graph.done && graph.queued == 0)
            {
                parkLocked(r);
                struct Unpark
                {
                    Runtime& r;
                    std::unique_lock<std::mutex>& lock;
                    ~Unpark() { unparkLocked(r, lock); }
                } unpark{r, lock};
                if (idleOn())
                {
                    const bool othersReady = !r.ready.empty();
                    const std::uint64_t pushesBefore = r.pushes.load(std::memory_order_relaxed);
                    const auto start = std::chrono::steady_clock::now();
                    graph.cv.wait(lock, [&] { return graph.done || graph.queued != 0; });
                    const std::uint64_t ns = nsSince(start);
                    // Other DAGs got tasks during the sleep (at most one push is this DAG's: the one that woke it).
                    if (othersReady || r.pushes.load(std::memory_order_relaxed) - pushesBefore > 1)
                        idleOwnForeignNs.fetch_add(ns, std::memory_order_relaxed);
                    idleOwnNs.fetch_add(ns, std::memory_order_relaxed);
                    idleOwnSleeps.fetch_add(1, std::memory_order_relaxed);
                    if (othersReady)
                        idleOwnReadyNs.fetch_add(ns, std::memory_order_relaxed);
                }
                else
                graph.cv.wait(lock, [&] { return graph.done || graph.queued != 0; });
            }
            if (graph.done)
                break;
            // AE_PRE_SPARE: while this thread waited for a slot, another may have taken the queued task.
            if (graph.queued == 0)
                continue;
            item = popOwnLocked(&graph);
        }
        execute(item.graph, item.index);
    }
    while (!ownWait() && graph.remaining.load(std::memory_order_acquire) != 0)
    {
        Item item;
        if (tryPop(item))
        {
            execute(item.graph, item.index);
            continue;
        }
        profLock(r.mutex, 0);
        std::unique_lock<std::mutex> lock(r.mutex, std::adopt_lock);
        r.cv.wait(lock, [&] {
            return !r.ready.empty() || graph.remaining.load(std::memory_order_acquire) == 0;
        });
    }
    if (spanOn())
    {
        std::vector<double> finish(dag.n, 0);
        double longest = 0;
        // AE_PRE_LOOPSPAN: each task's predecessor on its longest path, and the path's last task.
        std::vector<std::uint32_t> via(dag.n, UINT32_MAX);
        std::uint32_t last = UINT32_MAX;
        for (std::uint32_t i = 0; i < dag.n; ++i)
        {
            finish[i] += graph.span[i];
            if (last == UINT32_MAX || finish[i] > longest)
                last = i;
            longest = std::max(longest, finish[i]);
            for (std::uint32_t j : dag.succ[i])
                if (finish[i] > finish[j])
                {
                    finish[j] = finish[i];
                    via[j] = i;
                }
        }
        // AE_PRE_LOOPSPAN: the span with every loop pass edge-free (a pass's DAG costs its longest task).
        double freeLongest = 0;
        if (loopSpanOn())
        {
            std::vector<double> freeFinish(dag.n, 0);
            for (std::uint32_t i = 0; i < dag.n; ++i)
            {
                freeFinish[i] += graph.spanFree[i];
                freeLongest = std::max(freeLongest, loopPass ? graph.spanFree[i] : freeFinish[i]);
                for (std::uint32_t j : dag.succ[i])
                    freeFinish[j] = std::max(freeFinish[j], freeFinish[i]);
            }
        }
        // c-full: conflicts outside the callees only.
        std::vector<double> localFinish(dag.n, 0);
        double localLongest = 0;
        // c-v22: plus start-to-start waits for other call sites' merges.
        std::vector<double> siteStart(dag.n, 0), siteFinish(dag.n, 0);
        double siteLongest = 0;
        const bool alt = dag.succLocal.size() == dag.n;
        for (std::uint32_t i = 0; alt && i < dag.n; ++i)
        {
            localFinish[i] += graph.spanLocal[i];
            localLongest = std::max(localLongest, localFinish[i]);
            for (std::uint32_t j : dag.succLocal[i])
                localFinish[j] = std::max(localFinish[j], localFinish[i]);
            siteFinish[i] = siteStart[i] + graph.spanSite[i];
            siteLongest = std::max(siteLongest, siteFinish[i]);
            for (std::uint32_t j : dag.succLocal[i])
                siteStart[j] = std::max(siteStart[j], siteFinish[i]);
            for (std::uint32_t j : dag.succStart[i])
                siteStart[j] = std::max(siteStart[j], siteStart[i]);
        }
        // Route b on the as-built DAG and on c-v22.
        std::vector<double> finishB(dag.n, 0), siteStartB(dag.n, 0), siteFinishB(dag.n, 0);
        double longestB = 0, siteLongestB = 0;
        for (std::uint32_t i = 0; i < dag.n; ++i)
        {
            finishB[i] += graph.spanB[i];
            longestB = std::max(longestB, finishB[i]);
            for (std::uint32_t j : dag.succ[i])
                finishB[j] = std::max(finishB[j], finishB[i]);
            if (!alt)
                continue;
            siteFinishB[i] = siteStartB[i] + graph.spanSiteB[i];
            siteLongestB = std::max(siteLongestB, siteFinishB[i]);
            for (std::uint32_t j : dag.succLocal[i])
                siteStartB[j] = std::max(siteStartB[j], siteFinishB[i]);
            for (std::uint32_t j : dag.succStart[i])
                siteStartB[j] = std::max(siteStartB[j], siteStartB[i]);
        }
        if (!alt)
        {
            localLongest = siteLongest = longest;
            siteLongestB = longestB;
        }
        const double wall = now() - runStart;
        if (loopSpanOn())
        {
            ++tlsLastDag.seq;
            tlsLastDag.wall = wall;
            tlsLastDag.span = longest;
            tlsLastDag.maxTask = 0;
            for (double t : graph.span)
                tlsLastDag.maxTask = std::max(tlsLastDag.maxTask, t);
            tlsLastDag.task = graph.span;
            tlsLastDag.critical.clear();
            for (std::uint32_t u = last; u != UINT32_MAX; u = via[u])
                tlsLastDag.critical.push_back(u);
            std::reverse(tlsLastDag.critical.begin(), tlsLastDag.critical.end());
            if (tlsSpanFrame)
                tlsSpanFrame->nestedFree += freeLongest;
            else
                rootFree += freeLongest;
        }
        if (tlsSpanFrame)
        {
            tlsSpanFrame->nestedWall += wall;
            tlsSpanFrame->nestedSpan += longest;
            tlsSpanFrame->nestedSite += siteLongest;
            tlsSpanFrame->nestedLocal += localLongest;
            tlsSpanFrame->nestedSpanB += longestB;
            tlsSpanFrame->nestedSiteB += siteLongestB;
        }
        else
        {
            rootWall += wall;
            rootSpan += longest;
            rootSite += siteLongest;
            rootLocal += localLongest;
            rootSpanB += longestB;
            rootSiteB += siteLongestB;
        }
    }
    for (int i = 0; i < held; ++i)
        acquireShared();
}

WaitResult waitFor(const std::function<bool()>& done)
{
    WaitResult result;
    Runtime& r = rt();
    // The DAG whose task this thread is in: its ready tasks are what a free worker or this DAG's own waiter would
    // run next, and running one here nests it exactly as own-DAG waiting in run() does.
    GraphRun* own = tlsGraph;
    static const int nestCap = std::getenv("AE_INFLIGHT_NEST") ? std::max(0, std::atoi(std::getenv("AE_INFLIGHT_NEST"))) : 4;
    const bool help = own && ownWait() && tlsWaitNest < nestCap;
    result.nestCapped = own && ownWait() && !help;
    // As in run(): no shared hold while waiting, so a growth never waits for this thread.
    const int held = tlsShared;
    for (int i = 0; i < held; ++i)
        releaseShared();
    if (help)
        ++tlsWaitNest;
    const auto waitStart = std::chrono::steady_clock::now();
    for (;;)
    {
        Item item;
        bool got = false;
        {
            profLock(r.mutex, 0);
            std::unique_lock<std::mutex> lock(r.mutex, std::adopt_lock);
            bool parked = false; // AE_PRE_SPARE: this wait gave up its running slot
            for (;;)
            {
                if (done())
                    break;
                if (help && own->queued > 0)
                {
                    item = popOwnLocked(own);
                    got = true;
                    break;
                }
                if (!parked)
                {
                    parkLocked(r);
                    parked = true;
                }
                // done() and the queue are tested under the mutex; wake() and push() notify under it, so no
                // release or push between the test and the sleep is missed.
                ++result.sleeps;
                ++r.waiters;
                const auto sleepStart = std::chrono::steady_clock::now();
                const bool othersReady = !r.ready.empty();
                r.waitCv.wait(lock);
                const double slept = std::chrono::duration<double>(std::chrono::steady_clock::now() - sleepStart).count();
                result.slept += slept;
                if (othersReady)
                    result.sleptReady += slept;
                --r.waiters;
            }
            if (parked)
                unparkLocked(r, lock);
        }
        if (!got)
            break;
        execute(item.graph, item.index);
        ++result.helped;
    }
    result.waited = std::chrono::duration<double>(std::chrono::steady_clock::now() - waitStart).count();
    if (help)
        --tlsWaitNest;
    for (int i = 0; i < held; ++i)
        acquireShared();
    return result;
}

void wake()
{
    Runtime& r = rt();
    profLock(r.mutex, 0);
    std::lock_guard<std::mutex> lock(r.mutex, std::adopt_lock);
    if (r.waiters > 0)
        r.waitCv.notify_all();
}

void exclusive(const std::function<void()>& fn)
{
    exclusive(std::function<bool()>(), fn);
}

void exclusive(const std::function<bool()>& needed, const std::function<void()>& fn)
{
    Runtime& r = rt();
    if (!inPhase() || tlsExclusive > 0)
    {
        fn();
        return;
    }
    const int held = tlsShared;
    for (int i = 0; i < held; ++i)
        releaseShared();
    r.growthMutex.lock();
    // Room #5288: every fn runs under growthMutex, so a growth another thread
    // finished while this one queued is ordered before this test (its unlock,
    // this lock). When the caller's test finds nothing left to do, skip fn and
    // the drain and take the holds back.
    if (needed && !needed())
    {
        r.gateSkips.fetch_add(1, std::memory_order_relaxed);
        r.growthMutex.unlock();
        for (int i = 0; i < held; ++i)
            acquireShared();
        return;
    }
    // Room #5317 (1b): announce the growth only once it is certain, so a thread
    // queued on growthMutex does not stop task starts elsewhere. This increment
    // pairs with acquireShared (store held, then load growthPending, both
    // seq_cst): after it, the drain below sees every task that started.
    r.growthPending.fetch_add(1, std::memory_order_seq_cst);
    // Every thread that exists (spares included: a spare created after this load sees growthPending first).
    const unsigned exist = r.spawned.load(std::memory_order_seq_cst) + 1;
    for (unsigned i = 0; i < exist; ++i)
        while (r.flags[i].held.load(std::memory_order_seq_cst) != 0)
            std::this_thread::yield();
    ++tlsExclusive;
    r.growths.fetch_add(1, std::memory_order_relaxed);
    fn();
    --tlsExclusive;
    r.growthMutex.unlock();
    r.growthPending.fetch_sub(1, std::memory_order_seq_cst);
    for (int i = 0; i < held; ++i)
        acquireShared();
}

double spanClock()
{
    return spanOn() ? now() : 0;
}

void addSplittable(double seconds)
{
    if (tlsSpanFrame)
        tlsSpanFrame->splittable += seconds;
    else
        rootOwnSplittable += seconds;
}

bool inExclusive()
{
    return tlsExclusive > 0;
}

void profLock(std::mutex& m, int kind)
{
    if (!lockProfOn() || m.try_lock())
    {
        if (!lockProfOn())
            m.lock();
        return;
    }
    const auto start = std::chrono::steady_clock::now();
    m.lock();
    ++lockProf::blocked[kind];
    lockProf::blockedNs[kind] += static_cast<std::uint64_t>(std::chrono::duration_cast<std::chrono::nanoseconds>(
                                     std::chrono::steady_clock::now() - start).count());
}

void printStats()
{
    Runtime& r = rt();
    if (lockProfOn())
        std::fprintf(stderr, "AE_PRE_LOCKPROF queue_blocked=%llu queue_blocked_s=%.4f memo_blocked=%llu memo_blocked_s=%.4f "
                     "spawn_s=%.4f\n", (unsigned long long)lockProf::blocked[0].load(), lockProf::blockedNs[0].load() / 1e9,
                     (unsigned long long)lockProf::blocked[1].load(), lockProf::blockedNs[1].load() / 1e9,
                     lockProf::spawnNs.load() / 1e9);
    std::fprintf(stderr, "AE_PRE_STATS threads=%u tasks=%llu dags=%llu edges=%llu growths=%llu gate_skips=%llu steals=%llu pushes=%llu wait_own=%d\n",
                 r.threads, (unsigned long long)r.tasks.load(), (unsigned long long)r.dags.load(),
                 (unsigned long long)r.edges.load(), (unsigned long long)r.growths.load(),
                 (unsigned long long)r.gateSkips.load(), (unsigned long long)r.steals.load(), (unsigned long long)r.pushes.load(),
                 ownWait() ? 1 : 0);
    if (countOn())
        std::fprintf(stderr, "AE_PRE_SPARE on=%d threads=%u peak_threads=%u peak_running=%d running_avg=%.3f "
                     "pool_wall_s=%.3f spares=%llu parks=%llu slot_waits=%llu slot_wait_s=%.4f cap_hits=%llu\n",
                     spareOn() ? 1 : 0, r.threads, r.threads == 0 ? 0u : r.spawned.load() + 1, r.peakRunning,
                     r.phaseWall > 0 ? r.runningArea / r.phaseWall : 0.0, r.phaseWall,
                     (unsigned long long)r.spares, (unsigned long long)r.parks, (unsigned long long)r.slotWaits,
                     r.slotWaitSeconds, (unsigned long long)r.spareCapHits);
    if (idleOn())
        std::fprintf(stderr, "AE_PRE_IDLE own_wait_slept_s=%.4f own_wait_slept_others_ready_s=%.4f own_wait_sleeps=%llu "
                     "own_wait_slept_others_queued_s=%.4f worker_idle_s=%.4f (owner asleep in run() for its DAG; free workers asleep on an empty queue)\n",
                     idleOwnNs.load() / 1e9, idleOwnReadyNs.load() / 1e9, (unsigned long long)idleOwnSleeps.load(),
                     idleOwnForeignNs.load() / 1e9, idleWorkerNs.load() / 1e9);
    if (spanOn())
        std::fprintf(stderr, "AE_PRE_SPAN work=%.3f span=%.3f parallelism=%.2f c_v22_span=%.3f c_v22_parallelism=%.2f "
                     "c_full_span=%.3f c_full_parallelism=%.2f (root DAGs only; one thread)\n",
                     rootWall, rootSpan, rootSpan > 0 ? rootWall / rootSpan : 0.0,
                     rootSite, rootSite > 0 ? rootWall / rootSite : 0.0,
                     rootLocal, rootLocal > 0 ? rootWall / rootLocal : 0.0);
    if (spanOn())
        std::fprintf(stderr, "AE_PRE_SPAN_B large_merges=%.3f (%.1f%% of work) b_span=%.3f b_parallelism=%.2f "
                     "b_c_v22_span=%.3f b_c_v22_parallelism=%.2f (merges split over unbounded threads)\n",
                     rootSplittable, rootWall > 0 ? 100 * rootSplittable / rootWall : 0.0,
                     rootSpanB, rootSpanB > 0 ? rootWall / rootSpanB : 0.0,
                     rootSiteB, rootSiteB > 0 ? rootWall / rootSiteB : 0.0);
    if (loopSpanOn())
        std::fprintf(stderr, "AE_PRE_LOOPSPAN all_passes_free span=%.3f parallelism=%.2f (every loop pass's DAG "
                     "edge-free: a pass costs its longest task; an upper bound)\n",
                     rootFree, rootFree > 0 ? rootWall / rootFree : 0.0);
}

bool loopSpanOn()
{
    static const bool on = spanOn() && std::getenv("AE_PRE_LOOPSPAN") != nullptr;
    return on;
}

void markLoopPass()
{
    tlsLoopPassNext = true;
}

const DagSpan& lastDagSpan()
{
    return tlsLastDag;
}

} // namespace pre
} // namespace SVF
