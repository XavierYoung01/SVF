//===- PreRuntime.cpp -- Pre-scheduled parallel runtime for the AE engine -===//

#include "AE/Svfexe/PreRuntime.h"
#include "AE/Core/HotCounters.h"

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
#include <ctime>
#ifdef __linux__
#include <sys/resource.h>
#endif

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
    // AE_PRE_PROF: when the last task finished (continuation delay).
    std::atomic<double> doneAt{0};
    // AE_PRE_WAIT_OWN (below): items of this DAG in the ready deque, the
    // DAG's completion, and the condition its waiting thread sleeps on. All
    // three are read and written under Runtime::mutex only.
    std::uint32_t queued = 0;
    bool done = false;
    std::condition_variable cv;
};

// AE_PRE_WAIT_OWN=1 (Boss #5469, measurement switch; default off): a thread
// waiting in run() for its DAG runs only that DAG's tasks, and sleeps on the
// DAG's own condition while none is ready. Workers still take any task. Only
// which thread runs a task changes; the DAG order and every task's work are
// the same.
bool ownWait()
{
    static const bool on = [] {
        const char* value = std::getenv("AE_PRE_WAIT_OWN");
        return value != nullptr && value[0] == '1';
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

// AE_PRE_PROF (Boss #4843): where each thread's phase time goes. idle: waiting
// for a ready task; spin: a task start held back by a pending growth;
// excl_wait: a growth waiting for the running tasks to stop; excl_run: the
// growth itself. busy = lifetime - idle - spin - excl_wait. foreign: tasks of
// another DAG run by a thread waiting for its nested DAG; cont: time from a
// nested DAG's last task to its caller resuming. A sampler thread records the
// number of busy threads every millisecond.
bool profOn()
{
    static const bool on = std::getenv("AE_PRE_PROF") != nullptr;
    return on;
}
const double processStart = now();
struct alignas(64) Prof
{
    double start = 0, end = 0, idle = 0, spin = 0, exclWait = 0, exclRun = 0;
    double foreign = 0, cont = 0, contMax = 0, cpu0 = 0, cpu = 0;
    std::uint64_t visits = 0, tasks = 0, foreignTasks = 0, contOver1ms = 0;
    long vcsw0 = 0, ivcsw0 = 0, vcsw = 0, ivcsw = 0;
    std::atomic<int> busy{0};
};
std::unique_ptr<Prof[]> profs;
std::thread sampler;
std::atomic<bool> samplerStop{false};
std::vector<std::uint64_t> busyHist;
double phaseStart = 0, phaseEnd = 0;
thread_local unsigned tlsIndex = 0;
double threadCpu()
{
    timespec ts{};
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}
// Context switches of the calling thread (Linux only; 0 elsewhere).
void threadSwitches(long& voluntary, long& involuntary)
{
#ifdef __linux__
    rusage usage{};
    getrusage(RUSAGE_THREAD, &usage);
    voluntary = usage.ru_nvcsw;
    involuntary = usage.ru_nivcsw;
#else
    voluntary = involuntary = 0;
#endif
}
struct Prof;
void profBegin(Prof& p);
void profEnd(Prof& p);
Prof* myProf()
{
    return profs ? &profs[tlsIndex] : nullptr;
}
void profBegin(Prof& p)
{
    p.start = now();
    p.cpu0 = threadCpu();
    threadSwitches(p.vcsw0, p.ivcsw0);
    p.busy.store(1, std::memory_order_relaxed);
}
void profEnd(Prof& p)
{
    p.end = now();
    p.cpu = threadCpu() - p.cpu0;
    long v = 0, i = 0;
    threadSwitches(v, i);
    p.vcsw = v - p.vcsw0;
    p.ivcsw = i - p.ivcsw0;
    p.busy.store(0, std::memory_order_relaxed);
}
struct ProfWait
{
    Prof* p;
    double Prof::*field;
    double t0 = 0;
    explicit ProfWait(double Prof::*f) : p(myProf()), field(f)
    {
        if (p)
        {
            t0 = now();
            p->busy.store(0, std::memory_order_relaxed);
        }
    }
    ~ProfWait()
    {
        if (p)
        {
            p->*field += now() - t0;
            p->busy.store(1, std::memory_order_relaxed);
        }
    }
};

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

void acquireShared()
{
    if (tlsShared++ > 0)
        return;
    Runtime& r = rt();
    std::atomic<int>& held = r.flags[tlsIndex].held;
    for (;;)
    {
        if (r.growthPending.load(std::memory_order_acquire) != 0)
        {
            ProfWait wait(&Prof::spin);
            while (r.growthPending.load(std::memory_order_acquire) != 0)
                std::this_thread::yield();
        }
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
        // its waiter can't have returned. Notify under the mutex anyway.
        hot::CountedLock<std::mutex> lock(r.mutex, hot::LockRuntimePush);
        r.ready.push_back(Item{graph, index});
        ++graph->queued;
        graph->cv.notify_one(); // the DAG's own waiter, if asleep
        r.cv.notify_one();      // a free worker (only workers sleep on r.cv)
        r.pushes.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    {
        hot::CountedLock<std::mutex> lock(r.mutex, hot::LockRuntimePush);
        r.ready.push_back(Item{graph, index});
    }
    r.pushes.fetch_add(1, std::memory_order_relaxed);
    r.cv.notify_one();
}

// AE_PRE_WAIT_OWN: take the most recently pushed item of graph; the caller
// holds r.mutex and has checked graph->queued > 0.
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
    hot::CountedLock<std::mutex> lock(r.mutex, hot::LockRuntimePop);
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
            rootSplittable += frame.splittable;
        }
        else
            (*graph->body)(index);
        releaseShared();
        r.tasks.fetch_add(1, std::memory_order_relaxed);
        if (Prof* p = myProf())
            ++p->tasks;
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
                if (ownWait())
                {
                    // The waiter returns only after seeing done under the
                    // mutex, so graph stays alive until this block ends.
                    std::lock_guard<std::mutex> lock(r.mutex);
                    if (profs)
                        graph->doneAt.store(now(), std::memory_order_relaxed);
                    graph->done = true;
                    graph->cv.notify_all();
                    return;
                }
                if (profs)
                    graph->doneAt.store(now(), std::memory_order_relaxed);
                std::lock_guard<std::mutex> lock(r.mutex);
                r.cv.notify_all();
            }
            return;
        }
        graph->remaining.fetch_sub(1, std::memory_order_acq_rel);
        index = next;
    }
}

void workerMain(unsigned index)
{
    tlsIndex = index;
    Runtime& r = rt();
    if (Prof* p = myProf())
        profBegin(*p);
    for (;;)
    {
        Item item;
        {
            std::unique_lock<std::mutex> lock(r.mutex);
            {
                ProfWait wait(&Prof::idle);
                r.cv.wait(lock, [&] { return r.stop.load() || !r.ready.empty(); });
            }
            if (r.ready.empty())
            {
                if (Prof* p = myProf())
                    profEnd(*p);
                return;
            }
            item = r.ready.back();
            r.ready.pop_back();
            if (ownWait())
                --item.graph->queued;
        }
        r.steals.fetch_add(1, std::memory_order_relaxed);
        execute(item.graph, item.index);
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
    r.flags.reset(new Runtime::Flag[r.threads]);
    tlsIndex = 0;
    if (profOn())
    {
        profs.reset(new Prof[r.threads]);
        busyHist.assign(r.threads + 1, 0);
        profBegin(profs[0]);
        phaseStart = profs[0].start;
        samplerStop = false;
        sampler = std::thread([threads = r.threads] {
            while (!samplerStop.load(std::memory_order_relaxed))
            {
                std::this_thread::sleep_for(std::chrono::milliseconds(1));
                unsigned busy = 0;
                for (unsigned i = 0; i < threads; ++i)
                    busy += profs[i].busy.load(std::memory_order_relaxed);
                ++busyHist[busy];
            }
        });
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
    {
        std::lock_guard<std::mutex> lock(r.mutex);
        r.stop = true;
    }
    r.cv.notify_all();
    for (std::thread& worker : r.workers)
        worker.join();
    r.workers.clear();
    r.phase = false;
    if (profs)
    {
        profEnd(profs[0]);
        phaseEnd = profs[0].end;
        samplerStop = true;
        sampler.join();
    }
}

void run(const Dag& dag, const std::function<void(std::uint32_t)>& body)
{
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
    // AE_PRE_WAIT_OWN: run only this DAG's tasks until it is done. The shared
    // holds stay released (above), so a growth never waits for this thread.
    // Progress: every queued item of this DAG can be taken by this thread or
    // a free worker; a task of it running on another thread finishes after
    // its own nested DAGs, whose depth is finite.
    while (ownWait())
    {
        Item item;
        {
            std::unique_lock<std::mutex> lock(r.mutex);
            if (!graph.done && graph.queued == 0)
            {
                ProfWait wait(&Prof::idle);
                graph.cv.wait(lock, [&] { return graph.done || graph.queued != 0; });
            }
            if (graph.done)
                break;
            item = popOwnLocked(&graph);
        }
        execute(item.graph, item.index);
    }
    while (!ownWait() && graph.remaining.load(std::memory_order_acquire) != 0)
    {
        Item item;
        if (tryPop(item))
        {
            Prof* p = item.graph != &graph ? myProf() : nullptr;
            const double t0 = p ? now() : 0;
            execute(item.graph, item.index);
            if (p)
            {
                p->foreign += now() - t0;
                ++p->foreignTasks;
            }
            continue;
        }
        std::unique_lock<std::mutex> lock(r.mutex);
        ProfWait wait(&Prof::idle);
        r.cv.wait(lock, [&] {
            return !r.ready.empty() || graph.remaining.load(std::memory_order_acquire) == 0;
        });
    }
    if (Prof* p = myProf())
    {
        const double doneAt = graph.doneAt.load(std::memory_order_relaxed);
        const double delay = doneAt > 0 ? now() - doneAt : 0;
        p->cont += delay;
        p->contMax = std::max(p->contMax, delay);
        p->contOver1ms += delay > 1e-3;
    }
    if (spanOn())
    {
        std::vector<double> finish(dag.n, 0);
        double longest = 0;
        for (std::uint32_t i = 0; i < dag.n; ++i)
        {
            finish[i] += graph.span[i];
            longest = std::max(longest, finish[i]);
            for (std::uint32_t j : dag.succ[i])
                finish[j] = std::max(finish[j], finish[i]);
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
    {
        ProfWait wait(&Prof::exclWait);
        r.growthMutex.lock();
    }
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
    {
        ProfWait wait(&Prof::exclWait);
        for (unsigned i = 0; i < r.threads; ++i)
            while (r.flags[i].held.load(std::memory_order_seq_cst) != 0)
                std::this_thread::yield();
    }
    ++tlsExclusive;
    r.growths.fetch_add(1, std::memory_order_relaxed);
    const double runStart = profs ? now() : 0;
    fn();
    if (Prof* p = myProf())
        p->exclRun += now() - runStart;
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

void countVisit()
{
    if (profs && rt().phase.load(std::memory_order_relaxed))
        ++profs[tlsIndex].visits;
}

void printStats()
{
    Runtime& r = rt();
    if (profs)
    {
        const double wall = phaseEnd - phaseStart;
        double busy = 0, idle = 0, spin = 0, exclWait = 0, exclRun = 0, foreign = 0, cont = 0, contMax = 0, cpu = 0;
        long vcsw = 0, ivcsw = 0;
        std::uint64_t visits = 0, tasks = 0, foreignTasks = 0, contOver = 0;
        for (unsigned i = 0; i < r.threads; ++i)
        {
            const Prof& p = profs[i];
            const double life = p.end - p.start;
            const double b = life - p.idle - p.spin - p.exclWait;
            busy += b;
            cpu += p.cpu;
            vcsw += p.vcsw;
            ivcsw += p.ivcsw;
            idle += p.idle;
            spin += p.spin;
            exclWait += p.exclWait;
            exclRun += p.exclRun;
            foreign += p.foreign;
            cont += p.cont;
            contMax = std::max(contMax, p.contMax);
            visits += p.visits;
            tasks += p.tasks;
            foreignTasks += p.foreignTasks;
            contOver += p.contOver1ms;
            std::fprintf(stderr, "AE_PRE_PROF_THREAD i=%u life=%.3f busy=%.3f cpu=%.3f idle=%.3f spin=%.3f "
                         "excl_wait=%.3f excl_run=%.3f tasks=%llu visits=%llu vcsw=%ld ivcsw=%ld\n", i, life, b, p.cpu,
                         p.idle, p.spin, p.exclWait, p.exclRun, (unsigned long long)p.tasks,
                         (unsigned long long)p.visits, p.vcsw, p.ivcsw);
        }
        std::fprintf(stderr, "AE_PRE_PROF threads=%u phase_start=%.3f phase_wall=%.3f busy=%.3f cpu=%.3f vcsw=%ld "
                     "ivcsw=%ld avg_busy=%.2f idle=%.3f spin=%.3f excl_wait=%.3f excl_run=%.3f growths=%llu visits=%llu tasks=%llu "
                     "us_per_visit=%.3f foreign_tasks=%llu foreign=%.3f cont=%.3f cont_over_1ms=%llu cont_max=%.3f\n",
                     r.threads, phaseStart - processStart, wall, busy, cpu, vcsw, ivcsw, wall > 0 ? busy / wall : 0.0,
                     idle, spin,
                     exclWait, exclRun, (unsigned long long)r.growths.load(), (unsigned long long)visits,
                     (unsigned long long)tasks, visits ? 1e6 * busy / visits : 0.0,
                     (unsigned long long)foreignTasks, foreign, cont, (unsigned long long)contOver, contMax);
        std::uint64_t samples = 0;
        for (std::uint64_t n : busyHist)
            samples += n;
        std::fprintf(stderr, "AE_PRE_PROF_HIST samples=%llu", (unsigned long long)samples);
        for (unsigned k = 0; k < busyHist.size(); ++k)
            if (busyHist[k])
                std::fprintf(stderr, " busy%u=%.1f%%", k, samples ? 100.0 * busyHist[k] / samples : 0.0);
        std::fprintf(stderr, "\n");
    }
    std::fprintf(stderr, "AE_PRE_STATS threads=%u tasks=%llu dags=%llu edges=%llu growths=%llu gate_skips=%llu steals=%llu pushes=%llu%s\n",
                 r.threads, (unsigned long long)r.tasks.load(), (unsigned long long)r.dags.load(),
                 (unsigned long long)r.edges.load(), (unsigned long long)r.growths.load(),
                 (unsigned long long)r.gateSkips.load(), (unsigned long long)r.steals.load(), (unsigned long long)r.pushes.load(),
                 ownWait() ? " wait_own=1" : "");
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
}

} // namespace pre
} // namespace SVF
