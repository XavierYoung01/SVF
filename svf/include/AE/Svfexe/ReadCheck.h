//===- ReadCheck.h -- AE_READ_CHECK scopes and tallies -------------------===//
//
//                     SVF: Static Value-Flow Analysis
//
// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU Affero General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU Affero General Public License for more details.
//
// You should have received a copy of the GNU Affero General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.
//
//===----------------------------------------------------------------------===//
//
// The diagnostic read check (AE_READ_CHECK=1; =2 adds the call path of each
// first miss). Every scalar a node's transfer or merge reads must be on the
// node's NodeScalarReads list, and every pack version it reads must be on its
// pack read list, unless the current memo task wrote it. Header-only, so the
// release interpreter and the pre-scheduled port share the scopes, the task
// rule and the line format:
//
//   AE_READ_CHECK reads= misses= distinct= refused_misses= refused_distinct=
//   AE_PACK_READ_CHECK reads= misses= distinct= refused_misses= refused_distinct=
//   AE_READ_MISS ... refused=0|1      AE_PACK_READ_MISS ... refused=0|1
//
// A memo task is one run of a function's top-level WTO component, with the
// callee activations it starts (Room #3190/#3193). A value whose defining
// node has already run in the innermost open task is the task's own and is
// not a key input. A miss is refused when the innermost task's component is
// one the skip-internal-calls guard always refuses: such a component never
// hits under that guard, so its misses are no key gap there (they are the
// input to the v2.4 caller-reuse analysis). misses counts all misses;
// refused_misses counts the refused ones; refused_distinct counts the
// (node, item) pairs that missed only in refused tasks. One thread.
//
//===----------------------------------------------------------------------===//

#ifndef SVF_AE_READCHECK_H
#define SVF_AE_READCHECK_H

#include "Graphs/ICFG.h"

#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <execinfo.h>
#include <mutex>
#include <set>
#include <unordered_set>
#include <utility>
#include <vector>

namespace SVF
{
namespace readcheck
{

/// AE_READ_CHECK is set.
inline bool on()
{
    static const bool enabled = std::getenv("AE_READ_CHECK") != nullptr;
    return enabled;
}

/// AE_READ_CHECK=2: print the call path of each first miss.
inline bool paths()
{
    static const bool enabled = std::getenv("AE_READ_CHECK") && std::strcmp(std::getenv("AE_READ_CHECK"), "2") == 0;
    return enabled;
}

/// While positive, this thread's reads are not checked: a memo probe, key
/// collection, an input install or a put-back.
inline thread_local int muted = 0;
struct Mute
{
    Mute() { ++muted; }
    ~Mute() { --muted; }
    Mute(const Mute&) = delete;
    Mute& operator=(const Mute&) = delete;
};

/// The node a predecessor merge reads for (null outside a merge). Its reads
/// count against that node's list, which holds its in-edges' and route branch
/// edges' refinement inputs.
inline thread_local const ICFGNode* mergeNode = nullptr;
struct MergeScope
{
    explicit MergeScope(const ICFGNode* node) : saved(mergeNode) { mergeNode = node; }
    ~MergeScope() { mergeNode = saved; }
    MergeScope(const MergeScope&) = delete;
    MergeScope& operator=(const MergeScope&) = delete;
    const ICFGNode* saved;
};

/// The cycle head whose iteration bookkeeping (head snapshots, widening and
/// narrowing comparisons) is reading, outside any node's transfer. Those
/// reads count against the head's list.
inline thread_local const ICFGNode* headNode = nullptr;
struct HeadScope
{
    explicit HeadScope(const ICFGNode* node) : saved(headNode) { headNode = node; }
    ~HeadScope() { headNode = saved; }
    HeadScope(const HeadScope&) = delete;
    HeadScope& operator=(const HeadScope&) = delete;
    const ICFGNode* saved;
};

/// The node a read counts against: the merge's, else the cycle head's, else
/// the transfer's.
inline const ICFGNode* readerNode(const ICFGNode* transfer)
{
    return mergeNode ? mergeNode : headNode ? headNode : transfer;
}

/// One open memo task: its component's head, whether skip-internal-calls
/// always refuses the component, and the nodes that have run in it so far.
struct Task
{
    const ICFGNode* head;
    bool refused;
    std::unordered_set<const ICFGNode*> ran;
};
inline thread_local std::vector<Task> tasks;

/// Opens a task around one run of a top-level component.
class TaskScope
{
public:
    TaskScope(const ICFGNode* head, bool refused) : open_(on())
    {
        if (open_)
            tasks.push_back(Task{head, refused, {}});
    }
    ~TaskScope()
    {
        if (open_)
            tasks.pop_back();
    }
    TaskScope(const TaskScope&) = delete;
    TaskScope& operator=(const TaskScope&) = delete;

private:
    bool open_;
};

/// A node's transfer starts: it runs in every open task (a callee activation
/// runs inside the task whose call started it).
inline void transferStarts(const ICFGNode* node)
{
    for (Task& task : tasks)
        task.ran.insert(node);
}

/// The innermost open task has already run node, so node's definitions read
/// now are the task's own.
inline bool ranInTask(const ICFGNode* node)
{
    return node && !tasks.empty() && tasks.back().ran.count(node) != 0;
}

/// skip-internal-calls always refuses the innermost open task's component.
inline bool taskRefused()
{
    return !tasks.empty() && tasks.back().refused;
}

/// Prints the call path of the current miss (AE_READ_CHECK=2).
inline void printPath(const char* line)
{
    if (!paths())
        return;
    void* frames[14];
    const int depth = backtrace(frames, 14);
    char** symbols = backtrace_symbols(frames, depth);
    for (int frame = 2; symbols && frame < depth; ++frame)
        std::fprintf(stderr, "%s_PATH %d %s\n", line, frame - 1, symbols[frame]);
    std::free(symbols);
}

/// One check's totals (AE_READ_CHECK or AE_PACK_READ_CHECK).
class Tally
{
public:
    explicit Tally(const char* name) : name_(name) {}

    /// The check ran in this process: its line is printed, with no reads too.
    void ran() { ran_.store(true, std::memory_order_relaxed); }
    void read() { reads_.fetch_add(1, std::memory_order_relaxed); }

    /// Records a miss of item at node in the innermost task; true the first
    /// time this (node, item) misses with this refused tag, when the caller
    /// prints its AE_..._MISS line.
    bool miss(std::uint64_t node, std::uint64_t item, bool refused)
    {
        std::lock_guard<std::mutex> lock(mutex_);
        ++misses_;
        if (refused)
            ++refusedMisses_;
        return (refused ? refusedSeen_ : gatedSeen_).emplace(node, item).second;
    }

    /// The totals line, if the check ran.
    void print()
    {
        if (!ran_.load(std::memory_order_relaxed))
            return;
        std::lock_guard<std::mutex> lock(mutex_);
        std::size_t refusedOnly = 0;
        for (const auto& key : refusedSeen_)
            refusedOnly += gatedSeen_.count(key) == 0;
        std::fprintf(stderr, "%s reads=%llu misses=%llu distinct=%zu refused_misses=%llu refused_distinct=%zu\n",
                     name_, static_cast<unsigned long long>(reads_.load()),
                     static_cast<unsigned long long>(misses_), gatedSeen_.size() + refusedOnly,
                     static_cast<unsigned long long>(refusedMisses_), refusedOnly);
    }

private:
    const char* name_;
    std::atomic<bool> ran_{false};
    std::atomic<std::uint64_t> reads_{0};
    std::mutex mutex_;
    std::uint64_t misses_ = 0, refusedMisses_ = 0;
    std::set<std::pair<std::uint64_t, std::uint64_t>> gatedSeen_, refusedSeen_;
};

} // namespace readcheck
} // namespace SVF

#endif // SVF_AE_READCHECK_H
