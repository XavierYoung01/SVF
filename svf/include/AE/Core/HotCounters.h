//===- HotCounters.h -- multi-thread hotspot counters (measurement only) --===//
//
// AE_HOT_COUNT (Room #5262): off-by-default counters for where tasks slow down
// at many threads. Each thread counts into its own block, so counting adds no
// shared writes; the blocks are summed and printed at exit as AE_HOT_COUNT
// lines. Without the variable, a counted lock is a plain lock and a count is
// one predictable branch. Results never depend on these counters.
//
//===----------------------------------------------------------------------===//

#ifndef AE_CORE_HOTCOUNTERS_H_
#define AE_CORE_HOTCOUNTERS_H_

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <vector>

namespace SVF
{
namespace hot
{

enum Id : unsigned
{
    EmptyPages,        // InitializationDomain::emptyPages(): one atomic increment on a process-wide control block
    EmptySmallValues,  // AddressDomain::emptySmallValues(): the same
    EmptyLocationIDs,  // LifetimeDomain::emptyLocationIDs(): the same
    BoxCopy,           // BoxAddressDomain copy constructor
    BoxAssign,         // BoxAddressDomain copy assignment
    LockDetector,      // detectorReportMutex (AEDetector.h)
    LockLedger,        // ledgerMutex (QueryLedger.cpp)
    LockS1,            // s1Mutex_ (AbstractStateManager.cpp)
    LockRecursiveMust, // recursiveMustWrittenMutex_
    LockMemo,          // componentMemoMutex (AbstractInterpretation.cpp)
    LockRuntimePush,   // the runtime's ready-deque mutex, push
    LockRuntimePop,    // the runtime's ready-deque mutex, tryPop
    Count
};

inline const char* name(unsigned id)
{
    static const char* const names[Count] = {
        "empty_pages", "empty_small_values", "empty_location_ids", "box_copy", "box_assign",
        "lock_detector", "lock_ledger", "lock_s1", "lock_recursive_must", "lock_memo",
        "lock_runtime_push", "lock_runtime_pop"};
    return names[id];
}

struct Block
{
    std::uint64_t count[Count] = {};
    std::uint64_t contended[Count] = {};
    double waitSeconds[Count] = {};
};

inline bool on()
{
    static const bool enabled = std::getenv("AE_HOT_COUNT") != nullptr;
    return enabled;
}

inline std::mutex& registryMutex()
{
    static std::mutex mutex;
    return mutex;
}

inline std::vector<Block*>& registry()
{
    static std::vector<Block*> blocks;
    return blocks;
}

inline void printAll()
{
    Block total;
    std::lock_guard<std::mutex> guard(registryMutex());
    for (const Block* b : registry())
        for (unsigned i = 0; i < Count; ++i)
        {
            total.count[i] += b->count[i];
            total.contended[i] += b->contended[i];
            total.waitSeconds[i] += b->waitSeconds[i];
        }
    for (unsigned i = 0; i < Count; ++i)
        std::fprintf(stderr, "AE_HOT_COUNT %s count=%llu contended=%llu wait_ms=%.1f\n", name(i),
                     (unsigned long long)total.count[i], (unsigned long long)total.contended[i],
                     1e3 * total.waitSeconds[i]);
}

/// This thread's block; blocks are never freed, so they outlive their threads.
inline Block& mine()
{
    thread_local Block* block = nullptr;
    if (!block)
    {
        block = new Block();
        std::lock_guard<std::mutex> guard(registryMutex());
        if (registry().empty())
            std::atexit(printAll);
        registry().push_back(block);
    }
    return *block;
}

inline void count(Id id)
{
    if (on())
        ++mine().count[id];
}

/// lock_guard that, under AE_HOT_COUNT, also counts acquisitions, acquisitions
/// that found the mutex held, and the time spent waiting for it.
template <class Mutex> class CountedLock
{
public:
    CountedLock(Mutex& mutex, Id id) : mutex_(mutex)
    {
        if (!on())
        {
            mutex_.lock();
            return;
        }
        Block& b = mine();
        ++b.count[id];
        if (mutex_.try_lock())
            return;
        ++b.contended[id];
        const auto start = std::chrono::steady_clock::now();
        mutex_.lock();
        b.waitSeconds[id] += std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    }
    ~CountedLock()
    {
        mutex_.unlock();
    }
    CountedLock(const CountedLock&) = delete;
    CountedLock& operator=(const CountedLock&) = delete;

private:
    Mutex& mutex_;
};

} // namespace hot
} // namespace SVF

#endif // AE_CORE_HOTCOUNTERS_H_
