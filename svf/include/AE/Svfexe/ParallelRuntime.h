//===- ParallelRuntime.h -- Ordered speculative events for the AE engine --===//
//
// P1 of the A+B prototype (parallel-dep-20261207/DESIGN.md, §6b).
//
// v2.1's driver creates events in its own order. Each event gets a position
// (its index in the enclosing event, under that event's position), runs on a
// worker with a private view of every journaled table, and logs each read
// with the version it resolved to. Writes are published as versions at the
// position of the event's current segment. Children commit into their parent
// in order; a commit first checks every logged read (same version, or an
// equal value), and an event whose check fails reruns. A committed event has
// therefore read what v2.1 gives it, so results equal v2.1.
//
//===----------------------------------------------------------------------===//

#ifndef SVF_AE_PARALLEL_RUNTIME_H
#define SVF_AE_PARALLEL_RUNTIME_H

#include <atomic>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <functional>
#include <memory>
#include <mutex>
#include <string>
#include <unordered_map>
#include <vector>

namespace SVF
{
class CallICFGNode;

namespace par
{

/// A position in v2.1's order. A proper prefix orders before its extensions.
struct Pos
{
    std::vector<std::uint32_t> path;
};
using PosPtr = std::shared_ptr<const Pos>;

int compare(const Pos& left, const Pos& right);
/// True when scope is a proper prefix of pos.
bool within(const Pos& pos, const Pos& scope);

/// Thrown inside an event to abandon the current attempt.
struct Abort
{
    const char* why;
};

class Event;

/// The state of one journaled table inside one event: the event's view, its
/// read log and the versions it (and its committed children) published.
class TableState
{
public:
    virtual ~TableState() = default;
    /// Publish this segment's writes at pos and forget which keys are loaded.
    virtual void closeSegment(const Event& event, const PosPtr& pos) = 0;
    /// Every logged read still resolves to its version or to an equal value.
    virtual bool validate(const char*& why) const = 0;
    /// Move reads that resolved outside scope, and published references, to parent.
    virtual void moveInto(TableState& parent, const Pos& scope, bool root) = 0;
    /// Remove every version listed as published here.
    virtual void withdraw() = 0;
    /// Drop versions inside scope that are older than the latest one this state published.
    virtual void trim(const Pos& scope) = 0;
    virtual std::size_t logSize() const = 0;
};

/// A journaled table known to the runtime.
class TableHandle
{
public:
    virtual ~TableHandle() = default;
    virtual std::unique_ptr<TableState> makeState() const = 0;
    virtual void beginPhase() = 0;
    /// Write the latest committed version of every key into the table.
    virtual void endPhase() = 0;
    virtual const char* tableName() const = 0;
    std::size_t parId = 0;
};

void registerTable(TableHandle* table);
void unregisterTable(TableHandle* table);

/// Scheduling hints: node ids an event is expected to read and may write.
struct Hints
{
    std::vector<std::uint32_t> reads;
    std::vector<std::uint32_t> writes;
};

/// Events are shared: the ready queue may still hold one after its parent
/// committed or discarded it, and a worker then skips it (already claimed).
class Event : public std::enable_shared_from_this<Event>
{
public:
    enum Status : int { Pending = 0, Running = 1, Finished = 2, Committed = 3 };

    PosPtr pos;
    Event* parent = nullptr;
    std::function<void()> body;
    std::vector<const CallICFGNode*> context;
    /// The context at submission: every attempt starts from it, since an
    /// aborted attempt can leave a pushed caller behind.
    std::vector<const CallICFGNode*> submittedContext;

    std::atomic<int> status{Pending};
    std::atomic<bool> claimed{false};
    std::atomic<bool> head{false};
    std::atomic<bool> cancelled{false};
    /// Set when an attempt starts first in order at every level up to the
    /// root under a non-speculative parent (the root is), or later by
    /// promote(). Its reads are v2.1's, it never aborts, and it applies
    /// summary-cache operations at once (DESIGN.md §7, G3).
    std::atomic<bool> nonSpeculative{false};
    /// promote() found a stale read in this attempt.
    bool promoteFailed = false;
    /// The parent's summary journal was recording when this event was
    /// submitted: the event's accesses belong to the parent's top frame.
    bool inheritRecording = false;
    /// The summary journal of the current attempt (summary::EventJournal).
    std::shared_ptr<void> journal;
    bool aborted = false;
    const char* abortWhy = nullptr;
    std::uint32_t attempt = 0;
    std::uint64_t startEpoch = 0;
    std::uint64_t growths = 0;
    /// Reads that a growth can change, with the epoch of the first read:
    /// the fields of a base object, a missing layout cell, or the whole layout.
    std::unordered_map<std::uint64_t, std::uint64_t> growthReads;
    std::uint64_t growthAll = ~std::uint64_t(0);
    std::uint64_t growthMin = ~std::uint64_t(0);

    // Positions and segments.
    std::uint32_t nextIndex = 0;
    PosPtr segment;
    std::vector<std::unique_ptr<TableState>> tables;
    std::vector<std::function<void()>> effects;

    // Children, committed in order.
    std::mutex childMutex;
    std::deque<std::shared_ptr<Event>> children;
    std::size_t committed = 0;
    std::unordered_map<std::uint32_t, std::size_t> lastWriter;

    // Hint dependences between siblings.
    std::mutex depMutex;
    bool depsReleased = false;
    std::vector<Event*> dependents;
    std::atomic<int> pendingDeps{0};
    std::size_t index = 0;
};

/// True while a parallel phase runs.
bool active();
/// Threads requested by AE_PAR_THREADS (0: v2.1's sequential driver).
unsigned threads();
/// The event running on this thread, or null.
Event* current();
/// The current event's state for table, opening a segment if needed.
TableState& state(Event& event, const TableHandle& table);
/// The event's state for table if it has one; never opens a segment (opening
/// one first drains every submitted child).
TableState* existingState(Event& event, const TableHandle& table);
/// The open segment's position (opening one if needed).
const PosPtr& segmentPosition(Event& event);
/// Count a keyed access made in a phase outside any event (expected 0).
void noteBypass();
/// The running event met a state that cannot occur in v2.1's order (a check
/// that would otherwise abort the process). A speculative event read values
/// that are not yet consistent with each other, and one of its reads fails
/// its commit check: the attempt aborts and reruns (counted as inconsistent).
/// Outside a phase, at the root or in a non-speculative event it is a real
/// error: print why and abort.
[[noreturn]] void speculationFailed(const char* why);
/// A whole-table operation: fatal inside an event of a phase.
void wholeTable(const char* table);

/// True inside a non-root event of a phase: visible effects must be deferred.
bool shouldDefer();
/// True outside a phase, outside events and in a non-speculative event.
bool nonSpeculative();
/// A speculative event that is now first in order at every level, under a
/// non-speculative parent, becomes non-speculative if every read it logged
/// is still current: every earlier event has committed, so none can change
/// and its commit check cannot fail. Tried at the running event's cache
/// operations and before each commit of a child (only while the journal
/// hooks ask for it). Returns nonSpeculative().
bool promote();
/// Commit every submitted child of the current event (no-op outside events).
void settle();

/// Hooks for the summary journal (SummaryCache.h): whether an event's
/// journal records, and the merge of a committed child into its parent.
struct JournalHooks
{
    bool (*recording)(Event& event) = nullptr;
    void (*commit)(Event& parent, Event& child) = nullptr;
    /// event became non-speculative: apply what it logged. Null: no promotion.
    void (*promoted)(Event& event) = nullptr;
};
void setJournalHooks(const JournalHooks& hooks);
/// Run fn when the current event commits at the root, in v2.1's order.
/// Outside a phase, or at the root, run it now.
void defer(std::function<void()> fn);
/// Submit a child of the current event. Outside a phase, run it now.
void submit(std::function<void()> body, const Hints& hints);
/// Commit every submitted child of the current event, in order.
void drain();
/// Before a loop iteration: a speculative event whose reads are already stale
/// aborts here (Reviewer's condition (d)), so it never iterates on a snapshot
/// that does not exist in v2.1.
void checkpoint();
/// Run root as one phase on the configured threads and return after it committed.
void runPhase(const std::vector<const CallICFGNode*>& context, std::function<void()> root);

/// What a growth changes, and what a read depends on.
inline std::uint64_t growthFields(std::uint32_t base)
{
    return (std::uint64_t(1) << 32) | base;
}
inline std::uint64_t growthLayout(std::uint32_t location)
{
    return (std::uint64_t(2) << 32) | location;
}
/// The running event read something growth of key can change.
void noteGrowthRead(std::uint64_t key);
/// The running event enumerated the whole memory layout.
void noteGrowthReadAll();

/// Growth of the PAG or the memory layout: a speculative event aborts; the
/// first event in order checks its reads and those of its enclosing events,
/// then stops every other thread until growthExit().
void growthEnter(std::uint64_t key);
void growthExit();

struct GrowthGuard
{
    explicit GrowthGuard(std::uint64_t key)
    {
        growthEnter(key);
    }
    ~GrowthGuard()
    {
        growthExit();
    }
    GrowthGuard(const GrowthGuard&) = delete;
    GrowthGuard& operator=(const GrowthGuard&) = delete;
};

/// AE_PAR_DEBUG: print failed checks (first 50).
bool debug();
std::string str(const Pos& pos);
void debugLine(const std::string& text);

/// Print the phase counters (AE_PAR_STATS line).
void printStats();

} // namespace par
} // namespace SVF

#endif // SVF_AE_PARALLEL_RUNTIME_H
