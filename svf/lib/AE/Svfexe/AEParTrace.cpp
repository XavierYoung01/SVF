//===- AEParTrace.cpp -- Work/span trace of the sequential AE fixpoint ---===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// See AEParTrace.h. The span is computed online: every dependence points to
// the latest closed event of a node, so a node keeps only the finish times of
// its latest event in each model.
#include "AE/Svfexe/AEParTrace.h"
#include "Graphs/ICFG.h"
#include "Graphs/ICFGNode.h"
#include "SVFValues/SVFStatements.h"
#include "SVFValues/SVFVariables.h"
#include "Util/SVFUtil.h"

#include <algorithm>
#include <chrono>
#include <fstream>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace SVF
{
namespace partrace
{
namespace
{
using Clock = std::chrono::steady_clock;
const Clock::time_point processStart = Clock::now();

double now()
{
    return std::chrono::duration<double>(Clock::now() - processStart).count();
}

// Span models.
//  D, C:   data and control, reads resolved per activation (per-activation storage);
//  AD, AC: data and control, reads resolved to the node's latest event (milestone 1);
//  ID, IC: D and C with each event's cost replaced by its intra-node group span;
//  FD:     D with the unit-level intra-node span.
enum Model { D = 0, C, AD, AC, ID, IC, FD, Models };

struct Latest
{
    double f[Models] = {};
    std::uint32_t activation = 0, anyActivation = 0;
    std::uint32_t event = 0; // index into Trace::records (AE_PAR_PATH)
    bool set = false;
};

// Critical-path reconstruction (AE_PAR_PATH): for the data and control models,
// each event remembers the dependence that determined its start.
constexpr std::uint32_t NoEvent = 0xffffffffu;
enum Edge : std::uint8_t { Barrier = 0, Self = 1, DataRead = 2, ControlRead = 3, Adopted = 4, Edges = 5 };
struct EventRecord
{
    std::uint32_t node, activation;
    float cost;
    std::uint32_t pred[2];
    std::uint8_t edge[2];
};

struct Frame
{
    std::uint32_t node;
    Kind kind;
};

constexpr unsigned Continuation = KindCount;
constexpr int Buckets = 8; // <1us, <10us, ..., <1s, >=1s
constexpr int Widths = 5;  // groups in the widest phase: 1, 2-3, 4-15, 16-63, >=64
constexpr std::uint32_t GroupSlots = 1u << 24;

int widthBucket(std::size_t groups)
{
    return groups <= 1 ? 0 : groups < 4 ? 1 : groups < 16 ? 2 : groups < 64 ? 3 : 4;
}

struct RegionStat
{
    std::size_t regions = 0, units = 0, groups = 0, split = 0, uncredited = 0, inner = 0;
    double time = 0, work = 0, spanGroup = 0, spanUnit = 0, p8 = 0;
    double widthTime[Widths] = {};
    std::size_t widthRegions[Widths] = {};
};

// One open region. Level 0 belongs to an event; level 1 runs inside a unit
// of level 0, and its savings shorten that unit.
struct Level
{
    bool open = false, unitOpen = false, credited = false;
    unsigned region = 0;
    double start = 0, unitStart = 0;
    std::size_t eventSerial = 0;
    std::uint32_t unitGroup = 0;
    // Inner regions inside the open unit, and inside the whole region.
    double unitOverhead = 0, unitSaveGroup = 0, unitSaveUnit = 0, innerOverhead = 0;
    // The open phase: group spans, units per group.
    std::vector<double> groupSpan;
    std::vector<std::uint32_t> groupUnits, touched;
    double phaseWork = 0, phaseMaxUnit = 0;
    std::size_t phaseUnits = 0;
    // Region accumulators (overhead-corrected).
    double work = 0, spanGroup = 0, spanUnit = 0, p8 = 0, rawUnits = 0;
    std::size_t units = 0, groups = 0, maxGroups = 0;

    void closePhase(double cIn)
    {
        double maxGroup = 0;
        for (std::uint32_t g : touched)
        {
            maxGroup = std::max(maxGroup, groupSpan[g] - groupUnits[g] * cIn);
            groupSpan[g] = 0;
            groupUnits[g] = 0;
        }
        const double w = std::max(0.0, phaseWork - phaseUnits * cIn);
        maxGroup = std::min(std::max(0.0, maxGroup), w);
        const double maxUnit = std::min(std::max(0.0, phaseMaxUnit - cIn), maxGroup);
        spanGroup += maxGroup;
        spanUnit += maxUnit;
        p8 += std::max(maxGroup, w / 8);
        work += w;
        rawUnits += phaseWork;
        units += phaseUnits;
        groups += touched.size();
        maxGroups = std::max(maxGroups, touched.size());
        touched.clear();
        phaseWork = phaseMaxUnit = 0;
        phaseUnits = 0;
    }

    void reset()
    {
        work = spanGroup = spanUnit = p8 = rawUnits = 0;
        unitOverhead = unitSaveGroup = unitSaveUnit = innerOverhead = 0;
        units = groups = maxGroups = 0;
        unitOpen = false;
    }
};

struct Intra
{
    bool on = false, calibrating = false;
    double cReg = 0, cExt = 0, cIn = 0;
    Level levels[2];
    unsigned depth = 0;
    std::size_t nested = 0;
    RegionStat stats[RegionCount];
};

struct ActivationStat
{
    const FunObjVar* fun = nullptr;
    double work = 0;
    std::size_t events = 0;
};

struct Trace
{
    bool on = std::getenv("AE_PAR_TRACE") != nullptr;
    std::vector<ActivationStat> activationStats;
    bool inFixpoint = false;
    std::vector<Latest> latest;
    std::vector<Frame> frames;
    std::vector<std::uint32_t> activations;
    std::vector<const FunObjVar*> activationFuns;
    std::uint32_t nextActivation = 0;
    std::size_t activationCount = 0, maxActivationDepth = 0;
    std::vector<const FunObjVar*> nodeFun;
    std::vector<char> nodeFunKnown;

    // The open event.
    bool open = false, pending = false;
    std::uint32_t node = 0, activation = 0;
    unsigned kind = 0;
    double start = 0, pendingTime = 0;
    double ready[Models] = {};
    // Path bookkeeping for models D (0) and C (1).
    // AE_PAR_DUMP=<file>: every event with all its dependences (small programs).
    const char* dumpPath = std::getenv("AE_PAR_DUMP");
    bool path = std::getenv("AE_PAR_PATH") != nullptr || dumpPath != nullptr;
    bool dumpHidden = std::getenv("AE_PAR_DUMP_HIDDEN") != nullptr;
    struct Dep
    {
        std::uint32_t event;
        std::uint8_t code; // edge | class << 4
        std::uint32_t detail;
    };
    std::vector<Dep> deps;
    std::vector<std::vector<Dep>> eventDeps;
    void addDep(std::uint32_t event, std::uint8_t code, std::uint32_t detail)
    {
        // Repeated reads of one value are common; keep the list short.
        const std::size_t n = deps.size();
        for (std::size_t k = n > 8 ? n - 8 : 0; k < n; ++k)
            if (deps[k].event == event && deps[k].code == code && deps[k].detail == detail)
                return;
        deps.push_back({event, code, detail});
    }
    int classOverride = -1;
    std::vector<std::uint8_t> eventKinds;
    std::vector<float> eventIntra; // AE_PAR_DUMP with AE_PAR_INTRA: intra-node cost
    std::vector<std::size_t> fixpointFirstEvent; // AE_PAR_DUMP: barrier positions
    std::vector<EventRecord> records;
    std::uint32_t readyFrom[2] = {NoEvent, NoEvent};
    std::uint8_t readyEdge[2] = {Barrier, Barrier};
    std::uint32_t spanEvent[2] = {NoEvent, NoEvent};
    double eventOverhead = 0, eventSaving = 0, eventSavingFine = 0;
    std::vector<std::uint32_t> writes, adopted;
    const FunObjVar* fun = nullptr;

    // Totals.
    double barrier[Models] = {};
    double span[Models] = {};
    double work = 0, workIntra = 0, rawWork = 0, overhead = 0, unattributed = 0, lastStamp = -1;
    double fixpointSeconds = 0, fixpointStart = 0;
    std::size_t events = 0, reads = 0, controlReads = 0, hiddenReads = 0, hiddenControlReads = 0, adoptions = 0;
    double kindWork[KindCount + 1] = {};
    std::size_t kindEvents[KindCount + 1] = {};
    double bucketWork[Buckets] = {};
    std::size_t bucketEvents[Buckets] = {};
    std::map<const FunObjVar*, double> funWork;
    std::vector<double> nodeWork;
    std::vector<std::uint32_t> nodeEvents;
    double deadline = std::getenv("AE_PAR_TRACE_DEADLINE") ? std::atof(std::getenv("AE_PAR_TRACE_DEADLINE")) : 0;
    bool partialReported = false;
    // Exclusive time by the kind of the innermost frame (Continuation: none).
    double segStart = 0;
    unsigned segKind = Continuation;
    double segWork[KindCount + 1] = {};
    // Work by dynamic cycle depth (0, 1, 2, 3+), counting cycles of callers.
    unsigned cycleDepth = 0, eventCycleDepth = 0;
    double depthWork[4] = {};
    Intra intra;

    Trace()
    {
        intra.on = on && std::getenv("AE_PAR_INTRA") != nullptr;
    }

    void tick(double t)
    {
        segWork[segKind] += t - segStart;
        segStart = t;
    }
    void retag()
    {
        segKind = frames.empty() ? Continuation : frames.back().kind;
    }
    std::vector<std::pair<std::string, double>> marks;
    const ICFG* icfg = nullptr;

    Latest& at(std::uint32_t id)
    {
        if (id >= latest.size())
            latest.resize(std::max<std::size_t>(id + 1, latest.size() * 2));
        return latest[id];
    }

    const FunObjVar* funOf(std::uint32_t id)
    {
        if (id >= nodeFun.size())
        {
            const std::size_t size = std::max<std::size_t>(id + 1, nodeFun.size() * 2);
            nodeFun.resize(size, nullptr);
            nodeFunKnown.resize(size, 0);
        }
        if (!nodeFunKnown[id])
        {
            nodeFunKnown[id] = 1;
            nodeFun[id] = icfg && icfg->hasICFGNode(id) ? icfg->getICFGNode(id)->getFun() : nullptr;
        }
        return nodeFun[id];
    }

    /// Per-activation storage: a node of a function on the call stack has a
    /// value only from its event in the innermost activation of that function.
    /// Nodes of other functions (returned callees) and globals keep their
    /// latest event.
    bool visible(std::uint32_t id, const Latest& l)
    {
        const FunObjVar* f = funOf(id);
        if (!f)
            return true;
        for (std::size_t i = activations.size(); i-- > 0;)
            if (activationFuns[i] == f)
                return l.activation == activations[i];
        return true;
    }

    /// Records l's event as the start dependence of model m (D or C) if it
    /// finishes later than the current one. Call before raising ready[m].
    void note(const Latest& l, Model m, Edge e)
    {
        const int i = m == D ? 0 : 1;
        if (path && l.f[m] > ready[m])
        {
            readyFrom[i] = l.event;
            readyEdge[i] = e;
        }
    }

    void openEvent(std::uint32_t id, unsigned k, double t)
    {
        open = true;
        pending = false;
        node = id;
        kind = k;
        start = t;
        activation = activations.empty() ? 0 : activations.back();
        std::copy(barrier, barrier + Models, ready);
        readyFrom[0] = readyFrom[1] = NoEvent;
        readyEdge[0] = readyEdge[1] = Barrier;
        eventOverhead = eventSaving = eventSavingFine = 0;
        writes.clear();
        adopted.clear();
        eventCycleDepth = cycleDepth;
        fun = funOf(id);
        deps.clear();
        const Latest& self = at(id);
        if (self.set && self.activation == activation)
        {
            if (dumpPath)
                addDep(self.event, Self, NoEvent);
            note(self, D, Self);
            note(self, C, Self);
            for (Model m : {D, C, ID, IC, FD})
                ready[m] = std::max(ready[m], self.f[m]);
        }
        if (self.set && self.anyActivation == activation)
            for (Model m : {AD, AC})
                ready[m] = std::max(ready[m], self.f[m]);
    }

    void closeEvent(double t)
    {
        const double raw = std::max(0.0, t - start);
        const double cost = std::max(0.0, raw - eventOverhead);
        const double intraCost = std::max(0.0, cost - eventSaving);
        const double fineCost = std::max(0.0, cost - eventSavingFine);
        Latest done;
        done.f[D] = ready[D] + cost;
        done.f[C] = std::max(ready[C], ready[D]) + cost;
        done.f[AD] = ready[AD] + cost;
        done.f[AC] = std::max(ready[AC], ready[AD]) + cost;
        done.f[ID] = ready[ID] + intraCost;
        done.f[IC] = std::max(ready[IC], ready[ID]) + intraCost;
        done.f[FD] = ready[FD] + fineCost;
        done.activation = done.anyActivation = activation;
        done.set = true;
        if (path)
        {
            done.event = static_cast<std::uint32_t>(records.size());
            records.push_back({node, activation, static_cast<float>(cost), {readyFrom[0], readyFrom[1]},
                               {readyEdge[0], readyEdge[1]}});
            if (dumpPath)
            {
                std::sort(deps.begin(), deps.end(), [](const Dep& a, const Dep& b)
                {
                    return std::tie(a.event, a.code, a.detail) < std::tie(b.event, b.code, b.detail);
                });
                deps.erase(std::unique(deps.begin(), deps.end(), [](const Dep& a, const Dep& b)
                {
                    return a.event == b.event && a.code == b.code && a.detail == b.detail;
                }), deps.end());
                eventDeps.push_back(deps);
                eventKinds.push_back(static_cast<std::uint8_t>(kind));
                if (intra.on)
                    eventIntra.push_back(static_cast<float>(intraCost));
            }
            if (done.f[D] > span[D])
                spanEvent[0] = done.event;
            if (done.f[C] > span[C])
                spanEvent[1] = done.event;
        }
        at(node) = done;
        for (std::uint32_t w : writes)
            at(w) = done;
        for (std::uint32_t a : adopted)
        {
            // Adoption is invisible to the node-keyed model, as in milestone 1.
            Latest& x = at(a);
            const bool wasSet = x.set;
            const double anyData = x.f[AD], anyControl = x.f[AC];
            const std::uint32_t anyActivation = x.anyActivation;
            x = done;
            if (wasSet)
            {
                x.f[AD] = anyData;
                x.f[AC] = anyControl;
                x.anyActivation = anyActivation;
            }
        }
        rawWork += raw;
        overhead += raw - cost;
        work += cost;
        workIntra += intraCost;
        for (int m = 0; m < Models; ++m)
            span[m] = std::max(span[m], done.f[m]);
        ++events;
        kindWork[kind] += cost;
        ++kindEvents[kind];
        int bucket = 0;
        for (double bound = 1e-6; bucket < Buckets - 1 && cost >= bound; bound *= 10)
            ++bucket;
        bucketWork[bucket] += cost;
        ++bucketEvents[bucket];
        funWork[fun] += cost;
        if (node >= nodeWork.size())
        {
            nodeWork.resize(node + 1);
            nodeEvents.resize(node + 1);
        }
        nodeWork[node] += cost;
        ++nodeEvents[node];
        depthWork[std::min(eventCycleDepth, 3u)] += cost;
        if (activation < activationStats.size())
        {
            activationStats[activation].work += cost;
            ++activationStats[activation].events;
        }
        open = false;
        pending = false;
    }

    /// A pending child event ended at pendingTime; time after it belongs to
    /// the enclosing frame, as a continuation event of that frame's node.
    bool materialize()
    {
        if (!open)
            return false;
        if (!pending)
            return true;
        if (frames.empty())
            return false;
        const double t = pendingTime;
        closeEvent(t);
        openEvent(frames.back().node, Continuation, t);
        return true;
    }

    void dependOn(std::uint32_t id, bool data, unsigned cls = 0, std::uint32_t detail = NoEvent)
    {
        if (data && classOverride >= 0)
            cls = static_cast<unsigned>(classOverride);
        const Latest& l = at(id);
        if (!l.set)
            return;
        if (data)
        {
            ++reads;
            ready[AD] = std::max(ready[AD], l.f[AD]);
        }
        else
            ++controlReads;
        ready[AC] = std::max(ready[AC], l.f[AC]);
        if (!visible(id, l))
        {
            ++(data ? hiddenReads : hiddenControlReads);
            // AE_PAR_DUMP_HIDDEN: also dump these reads (edge 5 data, 6 control),
            // so a model can keep one state per node (the warm start) while the
            // D and C spans stay per activation.
            if (dumpPath && dumpHidden)
                addDep(l.event, static_cast<std::uint8_t>((data ? 5 : 6) | (cls << 4)), detail);
            return;
        }
        if (dumpPath)
            addDep(l.event, static_cast<std::uint8_t>((data ? DataRead : ControlRead) | (cls << 4)), detail);
        if (data)
            note(l, D, DataRead);
        note(l, C, data ? DataRead : ControlRead);
        if (data)
            for (Model m : {D, ID, FD})
                ready[m] = std::max(ready[m], l.f[m]);
        for (Model m : {C, IC})
            ready[m] = std::max(ready[m], l.f[m]);
    }
};

Trace& trace()
{
    static Trace t;
    return t;
}

void calibrate(Trace& t)
{
    // Overhead of an empty region, of a timed unit seen from outside, and the
    // time a timed unit measures for no work. Corrections subtract these.
    Intra& in = t.intra;
    in.calibrating = true;
    t.inFixpoint = true;
    const int regions = 200000, units = 1000000;
    double s = now();
    for (int i = 0; i < regions; ++i)
    {
        RegionScope region(MemMerge);
    }
    in.cReg = (now() - s) / regions;
    double raw = 0;
    s = now();
    {
        RegionScope region(MemMerge);
        for (int i = 0; i < units; ++i)
        {
            UnitScope unit(static_cast<std::uint64_t>(i & 63));
        }
        in.levels[0].closePhase(0);
        raw = in.levels[0].rawUnits;
    }
    const double outside = now() - s;
    in.cExt = std::max(0.0, (outside - in.cReg) / units);
    in.cIn = raw / units;
    in.levels[0].reset();
    in.calibrating = false;
    t.inFixpoint = false;
}
} // namespace

bool enabled()
{
    return trace().on;
}

bool intraEnabled()
{
    return trace().intra.on;
}

void beginFixpoint(const ICFG* icfg)
{
    Trace& t = trace();
    if (!t.on)
        return;
    if (t.intra.on && t.intra.cExt == 0)
        calibrate(t);
    t.icfg = icfg;
    t.inFixpoint = true;
    t.fixpointStart = now();
    t.lastStamp = t.fixpointStart;
    t.segStart = t.fixpointStart;
    t.segKind = Continuation;
    // A later run starts after everything before it.
    std::copy(t.span, t.span + Models, t.barrier);
    if (t.dumpPath)
        t.fixpointFirstEvent.push_back(t.records.size());
    t.marks.emplace_back("fixpoint_begin", t.fixpointStart);
}

void endFixpoint()
{
    Trace& t = trace();
    if (!t.on || !t.inFixpoint)
        return;
    const double end = now();
    t.tick(end);
    if (t.open)
    {
        const double close = t.pending ? t.pendingTime : end;
        t.closeEvent(close);
        t.unattributed += end - close;
    }
    else if (t.lastStamp >= 0)
        t.unattributed += end - t.lastStamp;
    t.frames.clear();
    t.inFixpoint = false;
    t.fixpointSeconds += end - t.fixpointStart;
    t.marks.emplace_back("fixpoint_end", end);
}

void enterFunction(const FunObjVar* fun)
{
    Trace& t = trace();
    if (!t.on || !t.inFixpoint)
        return;
    t.activations.push_back(++t.nextActivation);
    t.activationFuns.push_back(fun);
    if (t.activationStats.size() <= t.nextActivation)
        t.activationStats.resize(t.nextActivation + 1);
    t.activationStats[t.nextActivation].fun = fun;
    ++t.activationCount;
    t.maxActivationDepth = std::max(t.maxActivationDepth, t.activations.size());
}

void leaveFunction()
{
    Trace& t = trace();
    if (!t.on || !t.inFixpoint || t.activations.empty())
        return;
    t.activations.pop_back();
    t.activationFuns.pop_back();
}

void enterCycle()
{
    Trace& t = trace();
    if (t.on && t.inFixpoint)
        ++t.cycleDepth;
}

void leaveCycle()
{
    Trace& t = trace();
    if (t.on && t.inFixpoint && t.cycleDepth)
        --t.cycleDepth;
}

void push(const ICFGNode* n, Kind kind)
{
    Trace& t = trace();
    if (!t.inFixpoint || !n)
        return;
    const std::uint32_t id = n->getId();
    const double time = now();
    if (t.deadline > 0 && !t.partialReported && time > t.deadline)
    {
        // A capped run still reports the prefix of its fixpoint.
        t.partialReported = true;
        t.marks.emplace_back("partial_report", time);
        report();
    }
    t.tick(time);
    t.segKind = kind;
    if (!t.frames.empty() && t.frames.back().node == id)
    {
        t.frames.push_back({id, kind});
        return;
    }
    if (t.open)
    {
        if (t.pending)
        {
            if (t.node == id && (t.frames.empty() ||
                                 t.activation == (t.activations.empty() ? 0 : t.activations.back())))
            {
                // The same node resumes (merge, then transfer, then widening).
                t.pending = false;
                t.frames.push_back({id, kind});
                return;
            }
            const double gap = t.pendingTime;
            t.closeEvent(gap);
            if (!t.frames.empty())
            {
                t.openEvent(t.frames.back().node, Continuation, gap);
                t.closeEvent(time);
            }
            else
                t.unattributed += time - gap;
        }
        else
            t.closeEvent(time);
    }
    else if (t.lastStamp >= 0)
        t.unattributed += time - t.lastStamp;
    t.openEvent(id, kind, time);
    t.frames.push_back({id, kind});
}

void pop()
{
    Trace& t = trace();
    if (!t.inFixpoint || t.frames.empty())
        return;
    const double time = now();
    t.tick(time);
    const Frame f = t.frames.back();
    t.frames.pop_back();
    t.retag();
    if (!t.frames.empty() && t.frames.back().node == f.node)
        return;
    if (t.open && t.pending && t.node != f.node)
    {
        // A child of f ended earlier; f owned the time since.
        const double gap = t.pendingTime;
        t.closeEvent(gap);
        t.openEvent(f.node, Continuation, gap);
    }
    if (t.open)
    {
        t.pending = true;
        t.pendingTime = time;
    }
    t.lastStamp = time;
}

void read(const ICFGNode* n, ReadClass cls, std::uint32_t detail)
{
    Trace& t = trace();
    if (!t.inFixpoint || !n || !t.materialize())
        return;
    t.dependOn(n->getId(), true, cls, detail);
}

ClassScope::ClassScope(ReadClass cls, bool active) : on_(enabled() && active)
{
    if (on_)
    {
        Trace& t = trace();
        previous_ = t.classOverride;
        t.classOverride = static_cast<int>(cls);
    }
}

ClassScope::~ClassScope()
{
    if (on_)
        trace().classOverride = previous_;
}

void readControl(const ICFGNode* n)
{
    Trace& t = trace();
    if (!t.inFixpoint || !n || !t.materialize())
        return;
    t.dependOn(n->getId(), false);
}

void write(const ICFGNode* n)
{
    Trace& t = trace();
    if (!t.inFixpoint || !n || !t.materialize())
        return;
    if (n->getId() != t.node)
        t.writes.push_back(n->getId());
}

void adopt(const ICFGNode* n)
{
    Trace& t = trace();
    if (!t.inFixpoint || !n || !t.materialize())
        return;
    const std::uint32_t id = n->getId();
    const Latest& l = t.at(id);
    ++t.adoptions;
    if (l.set)
    {
        if (t.dumpPath)
            t.addDep(l.event, Adopted, NoEvent);
        t.note(l, D, Adopted);
        t.note(l, C, Adopted);
        for (Model m : {D, C, ID, IC, FD})
            t.ready[m] = std::max(t.ready[m], l.f[m]);
    }
    if (id != t.node)
        t.adopted.push_back(id);
}

bool regionBegin(Region region)
{
    Trace& t = trace();
    Intra& in = t.intra;
    if (!t.inFixpoint)
        return false;
    unsigned level = 0;
    if (in.depth == 1 && in.levels[0].unitOpen)
        level = 1;
    else if (in.depth > 0)
    {
        ++in.nested;
        return false;
    }
    Level& l = in.levels[level];
    l.reset();
    l.credited = level == 0 && !in.calibrating && t.materialize();
    l.open = true;
    l.region = region;
    l.eventSerial = t.events;
    in.depth = level + 1;
    l.start = now();
    return true;
}

void phase()
{
    Intra& in = trace().intra;
    if (in.depth == 0)
        return;
    Level& l = in.levels[in.depth - 1];
    if (!l.unitOpen)
        l.closePhase(in.cIn);
}

void regionEnd()
{
    Trace& t = trace();
    Intra& in = t.intra;
    if (in.depth == 0)
        return;
    const double end = now();
    const unsigned level = in.depth - 1;
    Level& l = in.levels[level];
    l.closePhase(in.cIn);
    l.open = false;
    in.depth = level;
    if (in.calibrating)
        return;
    const double time = std::max(0.0, end - l.start - l.units * in.cExt - l.innerOverhead);
    const double work = std::min(l.work, time);
    const double serial = time - work;
    const double spanGroup = std::min(l.spanGroup, work);
    const double spanUnit = std::min(l.spanUnit, spanGroup);
    RegionStat& s = in.stats[l.region];
    ++s.regions;
    s.units += l.units;
    s.groups += l.groups;
    s.time += time;
    s.work += work;
    s.spanGroup += serial + spanGroup;
    s.spanUnit += serial + spanUnit;
    s.p8 += serial + std::min(l.p8, work);
    const int width = widthBucket(l.maxGroups);
    s.widthTime[width] += time;
    ++s.widthRegions[width];
    const double overhead = l.units * in.cExt + in.cReg + l.innerOverhead;
    if (level == 1)
    {
        // Charged to the enclosing unit: its work loses the overhead, its
        // span also loses this region's savings.
        Level& outer = in.levels[0];
        outer.unitOverhead += overhead;
        outer.innerOverhead += overhead;
        outer.unitSaveGroup += work - spanGroup;
        outer.unitSaveUnit += work - spanUnit;
        ++s.inner;
        return;
    }
    if (!t.open)
    {
        ++s.uncredited;
        return;
    }
    t.eventOverhead += overhead;
    if (l.credited && t.events == l.eventSerial)
    {
        t.eventSaving += work - spanGroup;
        t.eventSavingFine += work - spanUnit;
    }
    else
        ++s.split;
}

bool unitBegin(std::uint64_t group)
{
    Intra& in = trace().intra;
    if (in.depth == 0)
        return false;
    Level& l = in.levels[in.depth - 1];
    if (l.unitOpen)
        return false;
    l.unitOpen = true;
    l.unitGroup = static_cast<std::uint32_t>(group % GroupSlots);
    l.unitOverhead = l.unitSaveGroup = l.unitSaveUnit = 0;
    l.unitStart = now();
    return true;
}

void unitEnd()
{
    Intra& in = trace().intra;
    const double end = now();
    if (in.depth == 0)
        return;
    Level& l = in.levels[in.depth - 1];
    const double work = std::max(0.0, end - l.unitStart - l.unitOverhead);
    const double group = std::max(0.0, work - l.unitSaveGroup);
    const double unit = std::max(0.0, work - l.unitSaveUnit);
    l.unitOpen = false;
    const std::uint32_t g = l.unitGroup;
    if (g >= l.groupSpan.size())
    {
        const std::size_t size =
            std::min<std::size_t>(GroupSlots, std::max<std::size_t>(g + 1, l.groupSpan.size() * 2));
        l.groupSpan.resize(size, 0);
        l.groupUnits.resize(size, 0);
    }
    l.groupSpan[g] += group;
    if (l.groupUnits[g]++ == 0)
        l.touched.push_back(g);
    l.phaseWork += work;
    ++l.phaseUnits;
    l.phaseMaxUnit = std::max(l.phaseMaxUnit, unit);
}

void mark(const char* name)
{
    Trace& t = trace();
    if (t.on)
        t.marks.emplace_back(name, now());
}

namespace
{
/// AE_PAR_DUMP: nodes, activations and events with every dependence; with
/// AE_PAR_INTRA, each event line ends with its intra-node cost in ns.
void dumpEvents(Trace& t)
{
    std::ofstream out(t.dumpPath);
    std::set<std::uint32_t> nodes;
    for (const EventRecord& r : t.records)
        nodes.insert(r.node);
    for (std::uint32_t id : nodes)
    {
        const ICFGNode* n = t.icfg && t.icfg->hasICFGNode(id) ? t.icfg->getICFGNode(id) : nullptr;
        std::string text = n ? n->toString() : std::string("?");
        for (char& c : text)
            if (c == '\n' || c == '\t')
                c = ' ';
        out << "N\t" << id << '\t' << (n && n->getFun() ? n->getFun()->getName() : std::string("<global>"))
            << '\t' << (n ? n->getSourceLoc() : std::string()) << '\t' << text << '\n';
    }
    for (std::size_t first : t.fixpointFirstEvent)
        out << "F\t" << first << '\n';
    for (std::size_t a = 1; a < t.activationStats.size(); ++a)
        if (t.activationStats[a].fun)
            out << "A\t" << a << '\t' << t.activationStats[a].fun->getName() << '\n';
    for (std::size_t e = 0; e < t.records.size(); ++e)
    {
        const EventRecord& r = t.records[e];
        out << "E\t" << e << '\t' << r.node << '\t' << unsigned(t.eventKinds[e]) << '\t' << r.activation
            << '\t' << static_cast<long long>(r.cost * 1e9) << '\t';
        bool first = true;
        for (const auto& dep : t.eventDeps[e])
        {
            out << (first ? "" : ",") << dep.event << ':' << unsigned(dep.code & 15) << ':' << unsigned(dep.code >> 4);
            if (dep.detail != NoEvent)
                out << ':' << dep.detail;
            first = false;
        }
        if (e < t.eventIntra.size())
            out << '\t' << static_cast<long long>(t.eventIntra[e] * 1e9);
        out << '\n';
    }
}
} // namespace

void report()
{
    Trace& t = trace();
    if (!t.on)
        return;
    if (t.dumpPath && !t.inFixpoint)
        dumpEvents(t);
    if (t.partialReported && !t.inFixpoint)
        SVFUtil::outs() << "AE_PAR_FINAL_REPORT\n";
    const double total = now();
    auto& out = SVFUtil::outs();
    out << "AE_PAR_MARKS total_s=" << total;
    for (const auto& [name, time] : t.marks)
        out << ' ' << name << '=' << time;
    out << '\n';
    const double w = t.work, u = t.unattributed;
    const double sd = t.span[D], sc = t.span[C];
    out << "AE_PAR_TRACE fixpoint_s=" << t.fixpointSeconds << " work_s=" << w << " raw_work_s=" << t.rawWork
        << " intra_overhead_s=" << t.overhead << " unattributed_s=" << u
        << " events=" << t.events << " reads=" << t.reads << " control_reads=" << t.controlReads
        << " hidden_reads=" << t.hiddenReads << " hidden_control_reads=" << t.hiddenControlReads
        << " adoptions=" << t.adoptions
        << " activations=" << t.activationCount << " max_activation_depth=" << t.maxActivationDepth
        << " span_data_s=" << sd << " span_control_s=" << sc
        << " parallelism_data=" << (sd > 0 ? w / sd : 0) << " parallelism_control=" << (sc > 0 ? w / sc : 0)
        << " span_any_data_s=" << t.span[AD] << " span_any_control_s=" << t.span[AC]
        << " parallelism_any_data=" << (t.span[AD] > 0 ? w / t.span[AD] : 0)
        << " parallelism_any_control=" << (t.span[AC] > 0 ? w / t.span[AC] : 0) << '\n';
    // Greedy-schedule (Brent) guarantee with the unattributed time kept serial.
    const auto brent = [&](const char* tag, Model data, Model control)
    {
        const double a = t.span[data], b = t.span[control];
        out << tag;
        for (int p : {2, 4, 8, 16, 32, 64})
            out << " p" << p << "_data=" << (w + u) / (w / p + a + u) << " p" << p << "_control="
                << (w + u) / (w / p + b + u);
        out << " limit_data=" << (w + u) / (a + u) << " limit_control=" << (w + u) / (b + u) << '\n';
    };
    brent("AE_PAR_BRENT", D, C);
    brent("AE_PAR_BRENT_ANY", AD, AC);
    if (t.intra.on)
    {
        const Intra& in = t.intra;
        out << "AE_PAR_INTRA calib_region_ns=" << in.cReg * 1e9 << " calib_unit_ext_ns=" << in.cExt * 1e9
            << " calib_unit_in_ns=" << in.cIn * 1e9 << " nested=" << in.nested << " work_intra_s=" << t.workIntra
            << " span_intra_data_s=" << t.span[ID] << " span_intra_control_s=" << t.span[IC]
            << " span_fine_data_s=" << t.span[FD] << '\n';
        brent("AE_PAR_BRENT_INTRA", ID, IC);
        const double f = t.span[FD];
        out << "AE_PAR_BRENT_FINE";
        for (int p : {2, 4, 8, 16, 32, 64})
            out << " p" << p << "_data=" << (w + u) / (w / p + f + u);
        out << " limit_data=" << (w + u) / (f + u) << '\n';
        static const char* regions[] = {"mem_merge", "pack_merge", "pack_stmt", "pack_cycle", "strlen", "node_stmts"};
        static const char* widths[] = {"w1", "w2_3", "w4_15", "w16_63", "w64"};
        for (unsigned r = 0; r < RegionCount; ++r)
        {
            const RegionStat& s = in.stats[r];
            out << "AE_PAR_REGION kind=" << regions[r] << " regions=" << s.regions << " units=" << s.units
                << " groups=" << s.groups << " split=" << s.split << " uncredited=" << s.uncredited
                << " inner=" << s.inner
                << " time_s=" << s.time << " unit_work_s=" << s.work << " serial_s=" << s.time - s.work
                << " span_group_s=" << s.spanGroup << " span_unit_s=" << s.spanUnit << " p8_s=" << s.p8;
            for (int b = 0; b < Widths; ++b)
                out << ' ' << widths[b] << "_s=" << s.widthTime[b] << ' ' << widths[b] << "_n=" << s.widthRegions[b];
            out << '\n';
        }
    }
    static const char* kinds[] = {"merge", "node", "cycle", "probe", "continuation"};
    out << "AE_PAR_KINDS";
    for (unsigned k = 0; k <= KindCount; ++k)
        out << ' ' << (k == KindCount ? "outside" : kinds[k]) << "_s=" << t.segWork[k];
    out << " continuation_events=" << t.kindEvents[KindCount] << '\n';
    out << "AE_PAR_CYCLE_DEPTH d0_s=" << t.depthWork[0] << " d1_s=" << t.depthWork[1]
        << " d2_s=" << t.depthWork[2] << " d3plus_s=" << t.depthWork[3] << '\n';
    static const char* buckets[] = {"lt1us", "lt10us", "lt100us", "lt1ms", "lt10ms", "lt100ms", "lt1s", "ge1s"};
    out << "AE_PAR_EVENT_SIZE";
    for (int b = 0; b < Buckets; ++b)
        out << ' ' << buckets[b] << "_n=" << t.bucketEvents[b] << ' ' << buckets[b] << "_s=" << t.bucketWork[b];
    out << '\n';
    std::vector<std::pair<double, const FunObjVar*>> funs;
    for (const auto& [f, s] : t.funWork)
        funs.emplace_back(s, f);
    std::sort(funs.rbegin(), funs.rend());
    std::vector<std::pair<double, std::uint32_t>> hot;
    for (std::uint32_t i = 0; i < t.nodeWork.size(); ++i)
        if (t.nodeWork[i] > 0)
            hot.emplace_back(t.nodeWork[i], i);
    std::sort(hot.rbegin(), hot.rend());
    for (std::size_t i = 0; i < hot.size() && i < 10; ++i)
    {
        const ICFGNode* n = t.icfg && t.icfg->hasICFGNode(hot[i].second) ? t.icfg->getICFGNode(hot[i].second) : nullptr;
        std::map<std::string, std::size_t> stmtKinds;
        if (n)
            for (const SVFStmt* s : n->getSVFStmts())
            {
                const char* k = SVFUtil::isa<LoadStmt>(s) ? "load" : SVFUtil::isa<StoreStmt>(s) ? "store"
                                : SVFUtil::isa<GepStmt>(s) ? "gep" : SVFUtil::isa<CopyStmt>(s) ? "copy"
                                : SVFUtil::isa<CallPE>(s) ? "callpe" : SVFUtil::isa<RetPE>(s) ? "retpe"
                                : SVFUtil::isa<AddrStmt>(s) ? "addr" : "other";
                ++stmtKinds[k];
            }
        out << "AE_PAR_HOT_NODE rank=" << i + 1 << " id=" << hot[i].second << " work_s=" << hot[i].first
            << " events=" << t.nodeEvents[hot[i].second] << " fun="
            << (n && n->getFun() ? n->getFun()->getName() : std::string("?"))
            << " stmts=" << (n ? n->getSVFStmts().size() : 0) << " kinds=";
        bool first = true;
        for (const auto& [k, c] : stmtKinds)
        {
            out << (first ? "" : ",") << k << ':' << c;
            first = false;
        }
        out << " loc=" << (n ? n->getSourceLoc() : std::string("?")) << '\n';
    }
    // Work of each function's first (cold) activation against its later
    // ones, which start from the states the earlier activations left.
    std::map<const FunObjVar*, std::vector<const ActivationStat*>> byFun;
    for (const ActivationStat& a : t.activationStats)
        if (a.fun)
            byFun[a.fun].push_back(&a);
    std::vector<std::pair<double, const FunObjVar*>> actFuns;
    for (const auto& [f, list] : byFun)
    {
        double sum = 0;
        for (const ActivationStat* a : list)
            sum += a->work;
        actFuns.emplace_back(sum, f);
    }
    std::sort(actFuns.rbegin(), actFuns.rend());
    for (std::size_t i = 0; i < actFuns.size() && i < 6; ++i)
    {
        const auto& list = byFun[actFuns[i].second];
        const ActivationStat* first = list.front();
        std::vector<std::size_t> laterEvents;
        double laterWork = 0, laterMax = 0;
        for (std::size_t k = 1; k < list.size(); ++k)
        {
            laterEvents.push_back(list[k]->events);
            laterWork += list[k]->work;
            laterMax = std::max(laterMax, list[k]->work);
        }
        std::sort(laterEvents.begin(), laterEvents.end());
        const std::size_t n = laterEvents.size();
        double meanEvents = 0;
        for (std::size_t e : laterEvents)
            meanEvents += static_cast<double>(e);
        out << "AE_PAR_ACTIVATIONS fun=" << actFuns[i].second->getName() << " activations=" << list.size()
            << " work_s=" << actFuns[i].first << " first_events=" << first->events << " first_work_s=" << first->work
            << " later_mean_events=" << (n ? meanEvents / n : 0)
            << " later_median_events=" << (n ? laterEvents[n / 2] : 0)
            << " later_max_events=" << (n ? laterEvents.back() : 0)
            << " later_mean_work_s=" << (n ? laterWork / n : 0) << " later_max_work_s=" << laterMax << '\n';
    }
    static const char* edgeNames[] = {"barrier", "self", "data", "control", "adopt"};
    for (int i = 0; t.path && i < 2; ++i)
    {
        // Walk the critical path back from the event that finishes last.
        std::size_t events = 0, crossings = 0, edges[Edges] = {};
        double cost = 0, edgeCost[Edges] = {};
        std::map<const FunObjVar*, double> funCost;
        std::map<const FunObjVar*, std::set<std::uint32_t>> funActivations;
        for (std::uint32_t e = t.spanEvent[i]; e != NoEvent;)
        {
            const EventRecord& r = t.records[e];
            ++events;
            cost += r.cost;
            const FunObjVar* f = t.funOf(r.node);
            funCost[f] += r.cost;
            funActivations[f].insert(r.activation);
            ++edges[r.edge[i]];
            edgeCost[r.edge[i]] += r.cost;
            if (r.pred[i] != NoEvent && t.records[r.pred[i]].activation != r.activation)
                ++crossings;
            e = r.pred[i];
        }
        out << "AE_PAR_PATH model=" << (i == 0 ? "data" : "control") << " events=" << events << " cost_s=" << cost
            << " activation_crossings=" << crossings;
        for (int k = 0; k < Edges; ++k)
            out << ' ' << edgeNames[k] << '=' << edges[k];
        std::vector<std::pair<double, const FunObjVar*>> pf;
        for (const auto& [f, c] : funCost)
            pf.emplace_back(c, f);
        std::sort(pf.rbegin(), pf.rend());
        out << " funs=";
        for (std::size_t k = 0; k < pf.size() && k < 6; ++k)
            out << (k ? "," : "") << (pf[k].second ? pf[k].second->getName() : std::string("<global>")) << ':'
                << pf[k].first << ':' << funActivations[pf[k].second].size();
        out << '\n';
    }
    out << "AE_PAR_TOP_FUNCTIONS";
    for (std::size_t i = 0; i < funs.size() && i < 12; ++i)
        out << ' ' << (funs[i].second ? funs[i].second->getName() : std::string("<global>")) << '='
            << funs[i].first;
    out << '\n';
}
} // namespace partrace
} // namespace SVF
