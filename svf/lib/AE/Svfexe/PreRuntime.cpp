//===- PreRuntime.cpp -- Pre-scheduled parallel runtime for the AE engine -===//

#include "AE/Svfexe/PreRuntime.h"

#include <atomic>
#include <condition_variable>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <memory>
#include <mutex>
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

bool tryPop(Item& item)
{
    Runtime& r = rt();
    std::lock_guard<std::mutex> lock(r.mutex);
    if (r.ready.empty())
        return false;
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
        acquireShared();
        (*graph->body)(index);
        releaseShared();
        r.tasks.fetch_add(1, std::memory_order_relaxed);
        std::uint32_t next = UINT32_MAX;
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
}

} // namespace pre
} // namespace SVF
