//===- ParallelRuntime.cpp -- Ordered speculative events -------------------===//

#include "AE/Svfexe/ParallelRuntime.h"

#include <algorithm>
#include <chrono>
#include <condition_variable>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <map>
#include <pthread.h>
#include <string>

namespace SVF
{
namespace par
{

int compare(const Pos& left, const Pos& right)
{
    const std::size_t common = std::min(left.path.size(), right.path.size());
    for (std::size_t i = 0; i < common; ++i)
        if (left.path[i] != right.path[i])
            return left.path[i] < right.path[i] ? -1 : 1;
    if (left.path.size() == right.path.size())
        return 0;
    return left.path.size() < right.path.size() ? -1 : 1;
}

bool within(const Pos& pos, const Pos& scope)
{
    if (pos.path.size() <= scope.path.size())
        return false;
    return std::equal(scope.path.begin(), scope.path.end(), pos.path.begin());
}

namespace
{

thread_local Event* tlsEvent = nullptr;
thread_local int tlsGrowthDepth = 0;

struct Counters
{
    std::atomic<std::uint64_t> events{0}, reruns{0}, aborts{0}, growthAborts{0},
        cancelled{0}, failedChecks{0}, growths{0}, bypass{0}, helped{0}, inline_{0}, staleGrowths{0}, staleLoops{0},
        nonSpeculative{0}, promoted{0}, promoteFailed{0}, inconsistent{0};
};

struct Runtime
{
    unsigned threads = 0;
    std::size_t window = 64;
    std::atomic<bool> active{false};

    std::mutex tableMutex;
    std::vector<TableHandle*> tables;

    // Pool.
    std::mutex mutex;
    std::condition_variable wake;
    // Weak: an event its parent already ran inline and freed is skipped.
    std::deque<std::weak_ptr<Event>> ready;
    bool stopping = false;
    std::vector<pthread_t> workers;

    // Growth barrier (guarded by mutex; pendingFlag mirrors growthPending).
    int running = 0;
    bool growthPending = false;
    std::atomic<bool> pendingFlag{false};
    std::condition_variable growthWake;
    std::atomic<std::uint64_t> epoch{0};

    Counters counters;
    JournalHooks hooks;

    Runtime()
    {
        if (const char* value = std::getenv("AE_PAR_THREADS"))
            threads = static_cast<unsigned>(std::max(0, std::atoi(value)));
        if (const char* value = std::getenv("AE_PAR_WINDOW"))
            window = static_cast<std::size_t>(std::max(1, std::atoi(value)));
    }
};

Runtime& rt()
{
    static Runtime runtime;
    return runtime;
}

std::mutex failedMutex;
std::map<std::string, std::uint64_t> failedReasons;

void noteFailed(const char* why)
{
    std::lock_guard<std::mutex> lock(failedMutex);
    ++failedReasons[why ? why : "?"];
}

// ---- Activity accounting for the growth barrier --------------------------

void enterRunning()
{
    Runtime& r = rt();
    std::unique_lock<std::mutex> lock(r.mutex);
    r.growthWake.wait(lock, [&] { return !r.growthPending; });
    ++r.running;
}

void leaveRunning()
{
    Runtime& r = rt();
    std::lock_guard<std::mutex> lock(r.mutex);
    --r.running;
    r.growthWake.notify_all();
}

// ---- Pool ------------------------------------------------------------------

/// Between two table accesses: give the running slot back while a growth waits.
void safepoint()
{
    Runtime& r = rt();
    if (!r.pendingFlag.load(std::memory_order_relaxed) || tlsGrowthDepth > 0)
        return;
    leaveRunning();
    enterRunning();
}

void enqueue(Event* event)
{
    Runtime& r = rt();
    {
        std::lock_guard<std::mutex> lock(r.mutex);
        r.ready.push_back(event->weak_from_this());
    }
    r.wake.notify_one();
}

bool claim(Event* event)
{
    bool expected = false;
    return event->claimed.compare_exchange_strong(expected, true);
}

void execute(Event* event);

void releaseDependents(Event* event)
{
    std::vector<Event*> dependents;
    {
        std::lock_guard<std::mutex> lock(event->depMutex);
        event->depsReleased = true;
        dependents.swap(event->dependents);
    }
    for (Event* dependent : dependents)
        if (dependent->pendingDeps.fetch_sub(1) == 1)
            enqueue(dependent);
}

void notifyAll()
{
    Runtime& r = rt();
    {
        std::lock_guard<std::mutex> lock(r.mutex);
    }
    r.wake.notify_all();
}

/// Wait until event has finished, running ready tasks meanwhile. The caller
/// holds a running slot; it is given back while waiting.
void waitFinished(Event* event)
{
    Runtime& r = rt();
    if (event->status.load() >= Event::Finished)
        return;
    leaveRunning();
    std::unique_lock<std::mutex> lock(r.mutex);
    while (event->status.load() < Event::Finished)
    {
        if (!r.ready.empty())
        {
            std::shared_ptr<Event> task = r.ready.front().lock();
            r.ready.pop_front();
            lock.unlock();
            if (task && claim(task.get()))
            {
                ++r.counters.helped;
                enterRunning();
                execute(task.get());
                leaveRunning();
            }
            lock.lock();
            continue;
        }
        r.wake.wait_for(lock, std::chrono::milliseconds(2));
    }
    lock.unlock();
    enterRunning();
}

void* workerMain(void*)
{
    Runtime& r = rt();
    for (;;)
    {
        std::shared_ptr<Event> task;
        {
            std::unique_lock<std::mutex> lock(r.mutex);
            r.wake.wait(lock, [&] { return r.stopping || !r.ready.empty(); });
            if (r.stopping && r.ready.empty())
                return nullptr;
            task = r.ready.front().lock();
            r.ready.pop_front();
        }
        if (!task || !claim(task.get()))
            continue;
        enterRunning();
        execute(task.get());
        leaveRunning();
    }
}

pthread_t spawn(void* (*fn)(void*), void* arg)
{
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, std::size_t(512) << 20);
    pthread_t thread;
    if (pthread_create(&thread, &attr, fn, arg) != 0)
    {
        std::fprintf(stderr, "AE_PAR: cannot create a thread\n");
        std::abort();
    }
    pthread_attr_destroy(&attr);
    return thread;
}

// ---- Events ----------------------------------------------------------------

bool globallyHead(const Event* event)
{
    for (; event; event = event->parent)
        if (!event->head.load())
            return false;
    return true;
}

TableState& tableState(Event& event, std::size_t id)
{
    if (event.tables.size() <= id)
        event.tables.resize(rt().tables.size());
    auto& slot = event.tables[id];
    if (!slot)
        slot = rt().tables[id]->makeState();
    return *slot;
}

void closeSegment(Event& event)
{
    safepoint();
    if (!event.segment)
        return;
    for (auto& table : event.tables)
        if (table)
            table->closeSegment(event, event.segment);
    event.segment.reset();
}

void cancelTree(Event& event)
{
    event.cancelled = true;
    std::lock_guard<std::mutex> lock(event.childMutex);
    for (std::size_t i = event.committed; i < event.children.size(); ++i)
        if (event.children[i])
            cancelTree(*event.children[i]);
}

/// Discard an attempt: cancel and wait for uncommitted children, withdraw every
/// version published by the attempt, and reset the event for a rerun.
void discard(Event& event)
{
    cancelTree(event);
    event.cancelled = false;
    std::vector<Event*> pending;
    {
        std::lock_guard<std::mutex> lock(event.childMutex);
        for (std::size_t i = event.committed; i < event.children.size(); ++i)
            if (event.children[i])
                pending.push_back(event.children[i].get());
    }
    for (Event* child : pending)
    {
        if (claim(child))
        {
            child->aborted = true;
            child->abortWhy = "cancelled";
            releaseDependents(child);
            child->status = Event::Finished;
        }
        else
            waitFinished(child);
        if (!child->aborted)
            for (auto& table : child->tables)
                if (table)
                    table->withdraw();
    }
    for (auto& table : event.tables)
        if (table)
            table->withdraw();
    event.tables.clear();
    event.effects.clear();
    event.journal.reset();
    event.segment.reset();
    event.nextIndex = 0;
    event.growths = 0;
    event.growthReads.clear();
    event.growthAll = event.growthMin = ~std::uint64_t(0);
    event.lastWriter.clear();
    std::lock_guard<std::mutex> lock(event.childMutex);
    event.children.clear();
    event.committed = 0;
}

struct Growth
{
    PosPtr grower;
    std::uint64_t key;
};
std::mutex growthLogMutex;
std::vector<Growth> growthLog; // growth number e moved the epoch from e to e + 1

/// Growth e changes a read made at epoch r when r <= e. A growth made by this
/// event or inside it is part of it; any other one ran earlier in order.
bool validateGrowth(const Event& event, const char*& why)
{
    const std::uint64_t now = rt().epoch.load();
    if (event.growthMin >= now)
        return true;
    std::lock_guard<std::mutex> lock(growthLogMutex);
    for (std::uint64_t e = event.growthMin; e < now && e < growthLog.size(); ++e)
    {
        const Growth& growth = growthLog[e];
        if (compare(*growth.grower, *event.pos) == 0 || within(*growth.grower, *event.pos))
            continue;
        bool hit = event.growthAll <= e;
        if (!hit)
        {
            auto read = event.growthReads.find(growth.key);
            hit = read != event.growthReads.end() && read->second <= e;
        }
        if (hit)
        {
            why = "growth";
            if (debug())
                debugLine("AE_PAR_FAIL growth event=" + str(*event.pos) + " grower=" + str(*growth.grower));
            return false;
        }
    }
    return true;
}

bool validate(Event& event, const char*& why)
{
    if (!validateGrowth(event, why))
        return false;
    for (const auto& table : event.tables)
        if (table && !table->validate(why))
            return false;
    return true;
}

void drainEvent(Event& event, std::size_t keep);

/// See par::promote(); runs on event's own thread.
bool promoteEvent(Event& event)
{
    if (event.nonSpeculative)
        return true;
    Runtime& r = rt();
    if (!r.hooks.promoted || event.promoteFailed || !event.parent || !event.parent->nonSpeculative ||
            !globallyHead(&event))
        return false;
    const char* why = nullptr;
    if (!validate(event, why))
    {
        // It fails its commit check too; stop trying in this attempt.
        event.promoteFailed = true;
        ++r.counters.promoteFailed;
        return false;
    }
    event.nonSpeculative = true;
    ++r.counters.promoted;
    r.hooks.promoted(event);
    return true;
}

void execute(Event* event)
{
    Runtime& r = rt();
    event->status = Event::Running;
    event->context = event->submittedContext;
    ++event->attempt;
    event->aborted = false;
    event->abortWhy = nullptr;
    event->startEpoch = r.epoch.load();
    event->growths = 0;
    event->growthReads.clear();
    event->growthAll = event->growthMin = ~std::uint64_t(0);
    event->journal.reset();
    event->promoteFailed = false;
    event->nonSpeculative = (!event->parent || event->parent->nonSpeculative) && globallyHead(event);
    ++r.counters.events;
    if (event->nonSpeculative)
        ++r.counters.nonSpeculative;
    Event* saved = tlsEvent;
    tlsEvent = event;
    try
    {
        if (event->cancelled)
            throw Abort{"cancelled"};
        event->body();
        closeSegment(*event);
        drainEvent(*event, 0);
        closeSegment(*event);
    }
    catch (const Abort& abort)
    {
        event->aborted = true;
        event->abortWhy = abort.why;
    }
    catch (const std::exception&)
    {
        event->aborted = true;
        event->abortWhy = "exception";
    }
    tlsEvent = saved;
    if (event->aborted && event->nonSpeculative)
    {
        // Its reads are v2.1's and its summary-cache operations are applied.
        std::fprintf(stderr, "AE_PAR: a non-speculative event aborted (%s) at %s\n",
                     event->abortWhy ? event->abortWhy : "?", str(*event->pos).c_str());
        std::abort();
    }
    if (event->aborted)
    {
        ++r.counters.aborts;
        if (event->abortWhy && std::string(event->abortWhy) == "growth")
            ++r.counters.growthAborts;
        if (event->abortWhy && std::string(event->abortWhy) == "cancelled")
            ++r.counters.cancelled;
        discard(*event);
    }
    // Finished is the last write: the parent may commit and free the event
    // as soon as it sees it.
    releaseDependents(event);
    event->status = Event::Finished;
    notifyAll();
}

/// Run child inline as the first event of its parent.
void rerunInline(Event& child)
{
    ++rt().counters.reruns;
    discard(child);
    child.status = Event::Pending;
    execute(&child);
}

void commitChild(Event& parent, Event& child)
{
    Runtime& r = rt();
    const bool root = parent.parent == nullptr;
    for (std::size_t id = 0; id < child.tables.size(); ++id)
    {
        auto& table = child.tables[id];
        if (!table)
            continue;
        table->trim(root ? Pos{} : *parent.pos);
        table->moveInto(tableState(parent, id), *parent.pos, root);
    }
    parent.growths += child.growths;
    for (const auto& [key, at] : child.growthReads)
    {
        auto [entry, fresh] = parent.growthReads.try_emplace(key, at);
        if (!fresh && at < entry->second)
            entry->second = at;
    }
    parent.growthAll = std::min(parent.growthAll, child.growthAll);
    parent.growthMin = std::min(parent.growthMin, child.growthMin);
    child.growthReads.clear();
    if (r.hooks.commit && child.journal)
        r.hooks.commit(parent, child);
    child.journal.reset();
    if (root)
    {
        Event* saved = tlsEvent;
        tlsEvent = nullptr;
        for (auto& effect : child.effects)
            effect();
        tlsEvent = saved;
    }
    else
        for (auto& effect : child.effects)
            parent.effects.push_back(std::move(effect));
    child.effects.clear();
    child.status = Event::Committed;
    (void)r;
}

/// Commit children in order until at most keep remain uncommitted.
void drainEvent(Event& event, std::size_t keep)
{
    for (;;)
    {
        Event* child = nullptr;
        {
            std::lock_guard<std::mutex> lock(event.childMutex);
            if (event.children.size() - event.committed <= keep)
                return;
            child = event.children[event.committed].get();
        }
        // Earlier children committed: the event itself may now be first in order.
        if (!event.nonSpeculative)
            promoteEvent(event);
        child->head = true;
        if (claim(child))
        {
            ++rt().counters.inline_;
            execute(child);
        }
        else
            waitFinished(child);
        const char* why = nullptr;
        if (child->aborted || !validate(*child, why))
        {
            if (!child->aborted)
            {
                ++rt().counters.failedChecks;
                noteFailed(why);
            }
            rerunInline(*child);
            if (child->aborted)
            {
                // The first child in order aborts only when its parent is
                // itself speculative (growth) or cancelled.
                throw Abort{child->abortWhy ? child->abortWhy : "child"};
            }
        }
        commitChild(event, *child);
        std::lock_guard<std::mutex> lock(event.childMutex);
        event.children[event.committed].reset();
        ++event.committed;
    }
}

Event* requireEvent()
{
    return tlsEvent;
}

} // namespace

// ---- Public interface ------------------------------------------------------

void registerTable(TableHandle* table)
{
    Runtime& r = rt();
    std::lock_guard<std::mutex> lock(r.tableMutex);
    table->parId = r.tables.size();
    r.tables.push_back(table);
}

void unregisterTable(TableHandle* table)
{
    Runtime& r = rt();
    std::lock_guard<std::mutex> lock(r.tableMutex);
    if (table->parId < r.tables.size() && r.tables[table->parId] == table)
        r.tables[table->parId] = nullptr;
}

bool active()
{
    return rt().active.load(std::memory_order_relaxed);
}

unsigned threads()
{
    return rt().threads;
}

Event* current()
{
    return tlsEvent;
}

const PosPtr& segmentPosition(Event& event)
{
    if (!event.segment)
    {
        if (event.cancelled)
            throw Abort{"cancelled"};
        safepoint();
        // Own accesses follow every submitted child.
        drainEvent(event, 0);
        auto pos = std::make_shared<Pos>();
        pos->path.reserve(event.pos->path.size() + 1);
        pos->path = event.pos->path;
        pos->path.push_back(event.nextIndex++);
        event.segment = std::move(pos);
    }
    return event.segment;
}

TableState& state(Event& event, const TableHandle& table)
{
    segmentPosition(event);
    return tableState(event, table.parId);
}

TableState* existingState(Event& event, const TableHandle& table)
{
    return table.parId < event.tables.size() ? event.tables[table.parId].get() : nullptr;
}

void noteBypass()
{
    ++rt().counters.bypass;
}

void speculationFailed(const char* why)
{
    Event* event = tlsEvent;
    if (!event || !active() || event->nonSpeculative)
    {
        std::fprintf(stderr, "AE: impossible state (%s)%s\n", why,
                     event && active() ? " in a non-speculative event" : "");
        std::abort();
    }
    ++rt().counters.inconsistent;
    throw Abort{why};
}

void wholeTable(const char* table)
{
    if (!active())
        return;
    if (!tlsEvent)
    {
        ++rt().counters.bypass;
        return;
    }
    std::fprintf(stderr, "AE_PAR: whole-table operation on %s inside an event\n", table);
    std::abort();
}

bool shouldDefer()
{
    return active() && tlsEvent && tlsEvent->parent;
}

bool nonSpeculative()
{
    return !active() || !tlsEvent || tlsEvent->nonSpeculative;
}

bool promote()
{
    Event* event = tlsEvent;
    if (!active() || !event)
        return true;
    return promoteEvent(*event);
}

void settle()
{
    // An open segment implies no uncommitted children (submit closes it).
    if (Event* event = tlsEvent; event && active())
        drainEvent(*event, 0);
}

void setJournalHooks(const JournalHooks& hooks)
{
    rt().hooks = hooks;
}

void defer(std::function<void()> fn)
{
    Event* event = tlsEvent;
    if (!event || !active() || !event->parent)
    {
        fn();
        return;
    }
    event->effects.push_back(std::move(fn));
}

void submit(std::function<void()> body, const Hints& hints)
{
    Event* parent = tlsEvent;
    if (!parent || !active())
    {
        body();
        return;
    }
    if (parent->cancelled)
        throw Abort{"cancelled"};
    closeSegment(*parent); // includes a safepoint
    // Keep the number of uncommitted children bounded.
    drainEvent(*parent, rt().window);

    // Not make_shared: a weak reference in the ready queue must not keep
    // the event's storage alive.
    std::shared_ptr<Event> child(new Event);
    auto pos = std::make_shared<Pos>();
    pos->path.reserve(parent->pos->path.size() + 1);
    pos->path = parent->pos->path;
    pos->path.push_back(parent->nextIndex++);
    child->pos = std::move(pos);
    child->parent = parent;
    child->body = std::move(body);
    child->context = parent->context;
    child->submittedContext = parent->context;
    child->inheritRecording = rt().hooks.recording && rt().hooks.recording(*parent);
    child->pendingDeps = 1;
    Event* raw = child.get();

    std::vector<Event*> deps;
    {
        std::lock_guard<std::mutex> lock(parent->childMutex);
        const std::size_t index = parent->children.size();
        raw->index = index;
        for (std::uint32_t node : hints.reads)
        {
            auto found = parent->lastWriter.find(node);
            if (found == parent->lastWriter.end() || found->second < parent->committed)
                continue;
            Event* writer = parent->children[found->second].get();
            if (writer && std::find(deps.begin(), deps.end(), writer) == deps.end())
                deps.push_back(writer);
        }
        for (std::uint32_t node : hints.writes)
            parent->lastWriter[node] = index;
        parent->children.push_back(std::move(child));
    }
    for (Event* dep : deps)
    {
        std::lock_guard<std::mutex> lock(dep->depMutex);
        if (dep->depsReleased)
            continue;
        dep->dependents.push_back(raw);
        ++raw->pendingDeps;
    }
    if (raw->pendingDeps.fetch_sub(1) == 1)
        enqueue(raw);
}

void drain()
{
    if (Event* event = tlsEvent; event && active())
    {
        closeSegment(*event);
        drainEvent(*event, 0);
    }
}

void checkpoint()
{
    Event* event = tlsEvent;
    if (!event || !active() || !event->parent || globallyHead(event))
        return;
    closeSegment(*event);
    drainEvent(*event, 0);
    const char* why = nullptr;
    if (!validate(*event, why))
    {
        ++rt().counters.staleLoops;
        throw Abort{"stale-loop"};
    }
}

namespace
{
struct RootJob
{
    std::vector<const CallICFGNode*> context;
    std::function<void()> body;
    std::exception_ptr error;
};

void* rootMain(void* arg)
{
    auto* job = static_cast<RootJob*>(arg);
    Runtime& r = rt();
    Event root;
    root.pos = std::make_shared<Pos>();
    root.context = job->context;
    root.head = true;
    root.nonSpeculative = true;
    root.claimed = true;
    root.status = Event::Running;
    root.startEpoch = r.epoch.load();
    enterRunning();
    tlsEvent = &root;
    try
    {
        job->body();
        closeSegment(root);
        drainEvent(root, 0);
        closeSegment(root);
    }
    catch (...)
    {
        job->error = std::current_exception();
    }
    tlsEvent = nullptr;
    leaveRunning();
    return nullptr;
}
} // namespace

void runPhase(const std::vector<const CallICFGNode*>& context, std::function<void()> body)
{
    Runtime& r = rt();
    {
        std::lock_guard<std::mutex> lock(r.tableMutex);
        for (TableHandle* table : r.tables)
            if (table)
                table->beginPhase();
    }
    r.stopping = false;
    r.active = true;
    for (unsigned i = 1; i < std::max(1u, r.threads); ++i)
        r.workers.push_back(spawn(workerMain, nullptr));
    RootJob job{context, std::move(body), nullptr};
    pthread_t root = spawn(rootMain, &job);
    pthread_join(root, nullptr);
    {
        std::lock_guard<std::mutex> lock(r.mutex);
        r.stopping = true;
    }
    r.wake.notify_all();
    for (pthread_t worker : r.workers)
        pthread_join(worker, nullptr);
    r.workers.clear();
    r.ready.clear();
    r.active = false;
    {
        std::lock_guard<std::mutex> lock(r.tableMutex);
        for (TableHandle* table : r.tables)
            if (table)
                table->endPhase();
    }
    if (job.error)
    {
        try
        {
            std::rethrow_exception(job.error);
        }
        catch (const Abort& abort)
        {
            std::fprintf(stderr, "AE_PAR: the root aborted (%s)\n", abort.why);
        }
        catch (const std::exception& error)
        {
            std::fprintf(stderr, "AE_PAR: the root threw: %s\n", error.what());
        }
        std::abort();
    }
}

namespace
{
thread_local std::uint64_t tlsGrowthKey = 0;
}

void noteGrowthRead(std::uint64_t key)
{
    Event* event = tlsEvent;
    if (!event || !active() || !event->parent)
        return;
    const std::uint64_t now = rt().epoch.load(std::memory_order_relaxed);
    event->growthReads.try_emplace(key, now);
    event->growthMin = std::min(event->growthMin, now);
}

void noteGrowthReadAll()
{
    Event* event = tlsEvent;
    if (!event || !active() || !event->parent)
        return;
    const std::uint64_t now = rt().epoch.load(std::memory_order_relaxed);
    event->growthAll = std::min(event->growthAll, now);
    event->growthMin = std::min(event->growthMin, now);
}

void growthEnter(std::uint64_t key)
{
    Event* event = tlsEvent;
    if (!event || !active())
        return;
    if (tlsGrowthDepth++ > 0)
        return;
    if (!globallyHead(event))
    {
        tlsGrowthDepth = 0;
        throw Abort{"growth"};
    }
    // A head event may have read stale versions before it became head. Grow
    // only if its reads, and those of every enclosing event, are still
    // current: then this is the growth v2.1 makes at this point.
    for (Event* scope = event; scope && scope->parent; scope = scope->parent)
    {
        const char* why = nullptr;
        if (!validate(*scope, why))
        {
            tlsGrowthDepth = 0;
            ++rt().counters.staleGrowths;
            throw Abort{"stale-growth"};
        }
    }
    tlsGrowthKey = key;
    Runtime& r = rt();
    std::unique_lock<std::mutex> lock(r.mutex);
    // Another first-in-order event cannot exist, so no growth is pending here.
    r.growthPending = true;
    r.pendingFlag = true;
    --r.running;
    r.growthWake.wait(lock, [&] { return r.running == 0; });
}

void growthExit()
{
    Event* event = tlsEvent;
    if (!event || !active())
        return;
    if (--tlsGrowthDepth > 0)
        return;
    Runtime& r = rt();
    {
        std::lock_guard<std::mutex> grown(growthLogMutex);
        growthLog.push_back(Growth{event->pos, tlsGrowthKey});
    }
    {
        std::lock_guard<std::mutex> lock(r.mutex);
        r.growthPending = false;
        r.pendingFlag = false;
        ++r.running;
        ++r.epoch;
        ++event->growths;
        ++r.counters.growths;
    }
    r.growthWake.notify_all();
}

bool debug()
{
    static const bool on = std::getenv("AE_PAR_DEBUG") != nullptr;
    return on;
}

std::string str(const Pos& pos)
{
    std::string text = "[";
    for (std::size_t i = 0; i < pos.path.size(); ++i)
        text += (i ? "," : "") + std::to_string(pos.path[i]);
    return text + "]";
}

void debugLine(const std::string& text)
{
    static std::atomic<int> printed{0};
    if (printed++ < 50)
        std::fprintf(stderr, "%s\n", text.c_str());
}

void printStats()
{
    Runtime& r = rt();
    const auto& c = r.counters;
    std::fprintf(stdout,
                 "AE_PAR_STATS threads=%u window=%zu events=%llu reruns=%llu aborts=%llu growth_aborts=%llu "
                 "cancelled=%llu failed_checks=%llu growths=%llu stale_growths=%llu stale_loops=%llu bypass=%llu helped=%llu inline=%llu "
                 "non_speculative=%llu promoted=%llu promote_failed=%llu inconsistent=%llu",
                 r.threads, r.window, (unsigned long long)c.events.load(), (unsigned long long)c.reruns.load(),
                 (unsigned long long)c.aborts.load(), (unsigned long long)c.growthAborts.load(),
                 (unsigned long long)c.cancelled.load(), (unsigned long long)c.failedChecks.load(),
                 (unsigned long long)c.growths.load(), (unsigned long long)c.staleGrowths.load(), (unsigned long long)c.staleLoops.load(),
                 (unsigned long long)c.bypass.load(),
                 (unsigned long long)c.helped.load(), (unsigned long long)c.inline_.load(),
                 (unsigned long long)c.nonSpeculative.load(), (unsigned long long)c.promoted.load(),
                 (unsigned long long)c.promoteFailed.load(), (unsigned long long)c.inconsistent.load());
    std::lock_guard<std::mutex> lock(failedMutex);
    for (const auto& [why, n] : failedReasons)
        std::fprintf(stdout, " failed_%s=%llu", why.c_str(), (unsigned long long)n);
    std::fprintf(stdout, "\n");
    std::fflush(stdout);
}

} // namespace par
} // namespace SVF
