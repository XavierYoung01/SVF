//===- PreRuntime.cpp -- Pre-scheduled parallel runtime for the AE engine -===//

#include "AE/Svfexe/PreRuntime.h"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <map>
#include <memory>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>
#ifdef __linux__
#include <sched.h>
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
    // AE_PRE_HANDOFF (diagnostic, Room #5230): the L3 group and thread each task started and finished on, the
    // predecessor whose finish released it, whether it ran as its releaser's continuation, and its wall time.
    std::vector<int> startGroup, finishGroup;
    std::vector<unsigned> startThread, finishThread;
    std::vector<std::uint32_t> releaser;
    std::vector<char> continued;
    std::vector<double> taskTime;
};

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
// AE_PRE_HANDOFF=1 (diagnostic, Room #5230; off by default): counts task handoffs that cross L3 cache groups. A
// CPU's group is the first CPU in its L3 `shared_cpu_list` (Linux sysfs). Without that topology (macOS) every thread
// counts as its own group, so the counts become cross-thread handoffs.
bool handoffOn()
{
    static const bool on = std::getenv("AE_PRE_HANDOFF") != nullptr;
    return on;
}
struct CacheGroups
{
    std::vector<int> ofCpu;
    bool sysfs = false;
};
const CacheGroups& cacheGroups()
{
    static const CacheGroups groups = [] {
        CacheGroups g;
#ifdef __linux__
        for (int cpu = 0, misses = 0; cpu < 4096 && misses < 64; ++cpu)
        {
            std::ifstream list("/sys/devices/system/cpu/cpu" + std::to_string(cpu) + "/cache/index3/shared_cpu_list");
            int first = -1;
            if (list >> first)
            {
                g.sysfs = true;
                misses = 0;
            }
            else
                ++misses;
            g.ofCpu.push_back(first);
        }
#endif
        return g;
    }();
    return groups;
}

double rootWall = 0, rootSpan = 0, rootSite = 0, rootLocal = 0, rootSpanB = 0, rootSiteB = 0, rootSplittable = 0;
double rootOwnSplittable = 0; // splittable time outside any task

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
    std::atomic<std::uint64_t> tasks{0}, dags{0}, edges{0}, growths{0}, steals{0}, pushes{0};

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

int currentGroup()
{
#ifdef __linux__
    const CacheGroups& g = cacheGroups();
    const int cpu = sched_getcpu();
    if (g.sysfs && cpu >= 0 && static_cast<std::size_t>(cpu) < g.ofCpu.size() && g.ofCpu[cpu] >= 0)
        return g.ofCpu[cpu];
#endif
    return -1 - static_cast<int>(tlsIndex);
}

struct HandoffTotals
{
    std::mutex mutex;
    unsigned long long tasks = 0, released = 0, cross = 0, continued = 0, continuedCross = 0, pushed = 0,
                       pushedCross = 0, pushedOtherThread = 0, edges = 0, edgeCross = 0, migrated = 0;
    double releasedTime = 0, crossTime = 0;
    std::map<int, unsigned long long> groupTasks;
};
HandoffTotals& handoffTotals()
{
    static HandoffTotals totals;
    return totals;
}

// Called by run() once every task of the graph has finished.
void addHandoffs(const GraphRun& graph)
{
    const Dag& dag = *graph.dag;
    HandoffTotals local;
    for (std::uint32_t i = 0; i < dag.n; ++i)
    {
        ++local.tasks;
        ++local.groupTasks[graph.startGroup[i]];
        local.migrated += graph.startGroup[i] != graph.finishGroup[i];
        for (std::uint32_t j : dag.succ[i])
        {
            ++local.edges;
            local.edgeCross += graph.finishGroup[i] != graph.startGroup[j];
        }
        const std::uint32_t p = graph.releaser[i];
        if (p == UINT32_MAX)
            continue;
        const bool cross = graph.finishGroup[p] != graph.startGroup[i];
        ++local.released;
        local.cross += cross;
        local.releasedTime += graph.taskTime[i];
        if (cross)
            local.crossTime += graph.taskTime[i];
        if (graph.continued[i])
        {
            ++local.continued;
            local.continuedCross += cross;
        }
        else
        {
            ++local.pushed;
            local.pushedCross += cross;
            local.pushedOtherThread += graph.finishThread[p] != graph.startThread[i];
        }
    }
    HandoffTotals& t = handoffTotals();
    std::lock_guard<std::mutex> lock(t.mutex);
    t.tasks += local.tasks;
    t.released += local.released;
    t.cross += local.cross;
    t.continued += local.continued;
    t.continuedCross += local.continuedCross;
    t.pushed += local.pushed;
    t.pushedCross += local.pushedCross;
    t.pushedOtherThread += local.pushedOtherThread;
    t.edges += local.edges;
    t.edgeCross += local.edgeCross;
    t.migrated += local.migrated;
    t.releasedTime += local.releasedTime;
    t.crossTime += local.crossTime;
    for (const auto& [group, n] : local.groupTasks)
        t.groupTasks[group] += n;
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
    {
        std::lock_guard<std::mutex> lock(r.mutex);
        r.ready.push_back(Item{graph, index});
    }
    r.pushes.fetch_add(1, std::memory_order_relaxed);
    r.cv.notify_one();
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
    std::lock_guard<std::mutex> lock(r.mutex);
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
        const double handoffStart = handoffOn() ? now() : 0;
        if (handoffOn())
        {
            graph->startGroup[index] = currentGroup();
            graph->startThread[index] = tlsIndex;
        }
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
        if (handoffOn())
        {
            graph->finishGroup[index] = currentGroup();
            graph->finishThread[index] = tlsIndex;
            graph->taskTime[index] = now() - handoffStart;
        }
        releaseShared();
        r.tasks.fetch_add(1, std::memory_order_relaxed);
        std::uint32_t next = UINT32_MAX;
        if (shuffleSeed())
        {
            std::vector<std::uint32_t> released;
            for (std::uint32_t successor : graph->dag->succ[index])
                if (graph->pending[successor].fetch_sub(1, std::memory_order_acq_rel) == 1)
                {
                    if (handoffOn())
                        graph->releaser[successor] = index;
                    released.push_back(successor);
                }
            std::shuffle(released.begin(), released.end(), shuffleRandom());
            for (std::uint32_t successor : released)
                if (next == UINT32_MAX && shuffleRandom()() % 2 == 0)
                {
                    next = successor;
                    if (handoffOn())
                        graph->continued[successor] = 1;
                }
                else
                    push(graph, successor);
        }
        else
        for (std::uint32_t successor : graph->dag->succ[index])
            if (graph->pending[successor].fetch_sub(1, std::memory_order_acq_rel) == 1)
            {
                if (handoffOn())
                    graph->releaser[successor] = index;
                if (next == UINT32_MAX)
                {
                    next = successor;
                    if (handoffOn())
                        graph->continued[successor] = 1;
                }
                else
                    push(graph, successor);
            }
        if (next == UINT32_MAX)
        {
            if (graph->remaining.fetch_sub(1, std::memory_order_acq_rel) == 1)
            {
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
    for (;;)
    {
        Item item;
        {
            std::unique_lock<std::mutex> lock(r.mutex);
            r.cv.wait(lock, [&] { return r.stop.load() || !r.ready.empty(); });
            if (r.ready.empty())
                return;
            item = r.ready.back();
            r.ready.pop_back();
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
    if (handoffOn())
    {
        graph.startGroup.assign(dag.n, 0);
        graph.finishGroup.assign(dag.n, 0);
        graph.startThread.assign(dag.n, 0);
        graph.finishThread.assign(dag.n, 0);
        graph.releaser.assign(dag.n, UINT32_MAX);
        graph.continued.assign(dag.n, 0);
        graph.taskTime.assign(dag.n, 0);
    }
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
    while (graph.remaining.load(std::memory_order_acquire) != 0)
    {
        Item item;
        if (tryPop(item))
        {
            execute(item.graph, item.index);
            continue;
        }
        std::unique_lock<std::mutex> lock(r.mutex);
        r.cv.wait(lock, [&] {
            return !r.ready.empty() || graph.remaining.load(std::memory_order_acquire) == 0;
        });
    }
    if (handoffOn())
        addHandoffs(graph);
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
    Runtime& r = rt();
    if (!inPhase() || tlsExclusive > 0)
    {
        fn();
        return;
    }
    const int held = tlsShared;
    r.growthPending.fetch_add(1, std::memory_order_seq_cst);
    for (int i = 0; i < held; ++i)
        releaseShared();
    r.growthMutex.lock();
    for (unsigned i = 0; i < r.threads; ++i)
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

void printStats()
{
    Runtime& r = rt();
    std::fprintf(stderr, "AE_PRE_STATS threads=%u tasks=%llu dags=%llu edges=%llu growths=%llu steals=%llu pushes=%llu\n",
                 r.threads, (unsigned long long)r.tasks.load(), (unsigned long long)r.dags.load(),
                 (unsigned long long)r.edges.load(), (unsigned long long)r.growths.load(),
                 (unsigned long long)r.steals.load(), (unsigned long long)r.pushes.load());
    if (handoffOn())
    {
        HandoffTotals& t = handoffTotals();
        std::lock_guard<std::mutex> lock(t.mutex);
        const auto pct = [](unsigned long long a, unsigned long long b) { return b ? 100.0 * a / b : 0.0; };
        double same = 0; // chance that two tasks drawn by the observed group shares start in the same group
        std::string shares;
        for (const auto& [group, n] : t.groupTasks)
        {
            const double p = t.tasks ? static_cast<double>(n) / t.tasks : 0;
            same += p * p;
            shares += (shares.empty() ? "" : ",") + std::to_string(group) + ":" + std::to_string(n);
        }
        std::fprintf(stderr, "AE_PRE_HANDOFF topology=%s groups_used=%zu tasks=%llu released=%llu cross=%llu "
                     "cross_pct=%.1f time_weighted_cross_pct=%.1f continued=%llu continued_cross=%llu pushed=%llu "
                     "pushed_cross=%llu pushed_cross_pct=%.1f pushed_other_thread=%llu edges=%llu edge_cross=%llu "
                     "edge_cross_pct=%.1f migrated=%llu random_cross_pct=%.1f group_tasks=%s\n",
                     cacheGroups().sysfs ? "sysfs" : "thread", t.groupTasks.size(), t.tasks, t.released, t.cross,
                     pct(t.cross, t.released), t.releasedTime > 0 ? 100.0 * t.crossTime / t.releasedTime : 0.0,
                     t.continued, t.continuedCross, t.pushed, t.pushedCross, pct(t.pushedCross, t.pushed),
                     t.pushedOtherThread, t.edges, t.edgeCross, pct(t.edgeCross, t.edges), t.migrated,
                     100.0 * (1 - same), shares.c_str());
    }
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
