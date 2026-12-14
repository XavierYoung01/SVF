//===- PreTrace.h -- AE_PRE_TRACE: node-level event trace (measurement) -===//
//
// Measurement only (Boss #5434 item 2, the ideal ceiling). With
// AE_PRE_TRACE=<prefix> and AE_PRE_THREADS=1 the engine records, in its
// one-thread order:
//   - one event per predecessor merge (Merge), node transfer (Transfer) and
//     cycle-head iteration check (Head), with the event's own time: its wall
//     time minus the events nested in it (a call's transfer holds the callee
//     activation's events);
//   - zero-time markers around each cycle-body pass (IterBegin, IterEnd);
//   - each function activation: its parent activation, call node and entry,
//     and the event range it covers.
// <prefix>.events (binary, Event records), <prefix>.acts and the node sets
// (<prefix>.nodes, written by AbstractInterpretation::preTraceDump) are read
// offline by ideal-ceiling.py. Off (unset), every hook is one predicted
// branch on a static flag.
//
//===----------------------------------------------------------------------===//

#ifndef SVF_AE_PRETRACE_H
#define SVF_AE_PRETRACE_H

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

namespace SVF
{
namespace pretrace
{

enum Kind : std::uint32_t { Merge = 0, Transfer = 1, Head = 2, IterBegin = 3, IterEnd = 4 };

struct Event
{
    std::uint32_t node;
    std::uint32_t act;
    std::uint32_t kind;
    std::uint32_t pad;
    std::uint64_t selfNs;
};

struct Activation
{
    std::uint32_t id, parent, callNode, entryNode;
    std::uint64_t firstEvent, endEvent; // events [firstEvent, endEvent) run inside it, nested ones included
};

inline const char* prefix()
{
    static const char* value = std::getenv("AE_PRE_TRACE");
    return value;
}

inline bool on()
{
    static const bool enabled = prefix() != nullptr;
    return enabled;
}

inline std::uint64_t nowNs()
{
    return static_cast<std::uint64_t>(std::chrono::duration_cast<std::chrono::nanoseconds>(
        std::chrono::steady_clock::now().time_since_epoch()).count());
}

struct State
{
    std::vector<Event> events;
    std::vector<Activation> acts;
    struct Open
    {
        std::uint64_t index;
        std::uint64_t resume;
    };
    std::vector<Open> open;           // open events, innermost last
    std::uint32_t act = 0;            // current activation (0: none)
    std::uint64_t phaseStart = 0, phaseNs = 0;
};

inline State& state()
{
    static State s;
    return s;
}

/// One merge, transfer or head check of node in the current activation.
class Scope
{
public:
    Scope(Kind kind, std::uint32_t node) : on_(on())
    {
        if (!on_)
            return;
        State& s = state();
        const std::uint64_t t = nowNs();
        if (!s.open.empty())
            s.events[s.open.back().index].selfNs += t - s.open.back().resume;
        s.open.push_back({s.events.size(), t});
        s.events.push_back(Event{node, s.act, kind, 0, 0});
    }
    ~Scope()
    {
        if (on_)
            close();
    }
    /// Ends the event before the scope does (once).
    void close()
    {
        if (!on_)
            return;
        on_ = false;
        State& s = state();
        const std::uint64_t t = nowNs();
        s.events[s.open.back().index].selfNs += t - s.open.back().resume;
        s.open.pop_back();
        if (!s.open.empty())
            s.open.back().resume = t;
    }
    Scope(const Scope&) = delete;
    Scope& operator=(const Scope&) = delete;

private:
    bool on_;
};

inline void mark(Kind kind, std::uint32_t node)
{
    if (!on())
        return;
    State& s = state();
    s.events.push_back(Event{node, s.act, kind, 0, 0});
}

/// One function activation (handleFunction).
class Act
{
public:
    Act(std::uint32_t entryNode, std::uint32_t callNode) : on_(on())
    {
        if (!on_)
            return;
        State& s = state();
        index_ = s.acts.size();
        const std::uint32_t id = static_cast<std::uint32_t>(index_ + 1);
        s.acts.push_back(Activation{id, s.act, callNode, entryNode, s.events.size(), 0});
        saved_ = s.act;
        s.act = id;
    }
    ~Act()
    {
        if (!on_)
            return;
        State& s = state();
        s.acts[index_].endEvent = s.events.size();
        s.act = saved_;
    }
    Act(const Act&) = delete;
    Act& operator=(const Act&) = delete;

private:
    bool on_;
    std::size_t index_ = 0;
    std::uint32_t saved_ = 0;
};

inline void phaseBegin()
{
    if (on())
        state().phaseStart = nowNs();
}

inline void phaseEnd()
{
    if (on())
        state().phaseNs = nowNs() - state().phaseStart;
}

/// Writes <prefix>.events and <prefix>.acts; returns false on an I/O error.
inline bool write()
{
    if (!on())
        return true;
    const State& s = state();
    const std::string base = prefix();
    std::FILE* events = std::fopen((base + ".events").c_str(), "wb");
    std::FILE* acts = std::fopen((base + ".acts").c_str(), "w");
    if (!events || !acts)
        return false;
    const bool ok = std::fwrite(s.events.data(), sizeof(Event), s.events.size(), events) == s.events.size();
    std::fprintf(acts, "# phase_ns=%llu events=%zu acts=%zu\n", (unsigned long long)s.phaseNs, s.events.size(),
                 s.acts.size());
    for (const Activation& a : s.acts)
        std::fprintf(acts, "%u %u %u %u %llu %llu\n", a.id, a.parent, a.callNode, a.entryNode,
                     (unsigned long long)a.firstEvent, (unsigned long long)a.endEvent);
    std::fclose(events);
    std::fclose(acts);
    std::fprintf(stderr, "AE_PRE_TRACE events=%zu acts=%zu phase_ns=%llu\n", s.events.size(), s.acts.size(),
                 (unsigned long long)s.phaseNs);
    return ok;
}

} // namespace pretrace
} // namespace SVF

#endif // SVF_AE_PRETRACE_H
