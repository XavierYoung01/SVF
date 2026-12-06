//===- AEParTrace.cpp -- Work/span trace of the sequential AE fixpoint ---===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// See AEParTrace.h. The span is computed online: every dependence points to
// the latest closed event of a node, so a node keeps only the finish times of
// its latest event in the two models.
#include "AE/Svfexe/AEParTrace.h"
#include "Graphs/ICFG.h"
#include "Graphs/ICFGNode.h"
#include "SVFValues/SVFVariables.h"
#include "Util/SVFUtil.h"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <string>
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

struct Latest
{
    double data = 0, control = 0;
    std::uint32_t activation = 0;
    bool set = false;
};

struct Frame
{
    std::uint32_t node;
    Kind kind;
};

constexpr unsigned Continuation = KindCount;
constexpr int Buckets = 8; // <1us, <10us, ..., <1s, >=1s

struct Trace
{
    bool on = std::getenv("AE_PAR_TRACE") != nullptr;
    bool inFixpoint = false;
    std::vector<Latest> latest;
    std::vector<Frame> frames;
    std::vector<std::uint32_t> activations;
    std::uint32_t nextActivation = 0;
    std::size_t activationCount = 0, maxActivationDepth = 0;

    // The open event.
    bool open = false, pending = false;
    std::uint32_t node = 0, activation = 0;
    unsigned kind = 0;
    double start = 0, pendingTime = 0, readyData = 0, readyControl = 0;
    std::vector<std::uint32_t> writes;
    const FunObjVar* fun = nullptr;

    // Totals.
    double barrierData = 0, barrierControl = 0;
    double work = 0, spanData = 0, spanControl = 0, unattributed = 0, lastStamp = -1;
    double fixpointSeconds = 0, fixpointStart = 0;
    std::size_t events = 0, reads = 0, controlReads = 0;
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

    void openEvent(std::uint32_t id, unsigned k, double t)
    {
        open = true;
        pending = false;
        node = id;
        kind = k;
        start = t;
        activation = activations.empty() ? 0 : activations.back();
        readyData = barrierData;
        readyControl = barrierControl;
        writes.clear();
        eventCycleDepth = cycleDepth;
        fun = nullptr;
        if (icfg && icfg->hasICFGNode(id))
            fun = icfg->getICFGNode(id)->getFun();
        const Latest& self = at(id);
        if (self.set && self.activation == activation)
        {
            readyData = std::max(readyData, self.data);
            readyControl = std::max(readyControl, self.control);
        }
    }

    void closeEvent(double t)
    {
        const double cost = std::max(0.0, t - start);
        const double data = readyData + cost;
        const double control = std::max(readyControl, readyData) + cost;
        Latest done{data, control, activation, true};
        at(node) = done;
        for (std::uint32_t w : writes)
            at(w) = done;
        work += cost;
        spanData = std::max(spanData, data);
        spanControl = std::max(spanControl, control);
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

    void dependOn(std::uint32_t id, bool data)
    {
        const Latest& l = at(id);
        if (!l.set)
            return;
        if (data)
        {
            ++reads;
            readyData = std::max(readyData, l.data);
        }
        else
            ++controlReads;
        readyControl = std::max(readyControl, l.control);
    }
};

Trace& trace()
{
    static Trace t;
    return t;
}
} // namespace

bool enabled()
{
    return trace().on;
}

void beginFixpoint(const ICFG* icfg)
{
    Trace& t = trace();
    if (!t.on)
        return;
    t.icfg = icfg;
    t.inFixpoint = true;
    t.fixpointStart = now();
    t.lastStamp = t.fixpointStart;
    t.segStart = t.fixpointStart;
    t.segKind = Continuation;
    // A later run starts after everything before it.
    t.barrierData = t.spanData;
    t.barrierControl = t.spanControl;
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

void enterFunction()
{
    Trace& t = trace();
    if (!t.on || !t.inFixpoint)
        return;
    t.activations.push_back(++t.nextActivation);
    ++t.activationCount;
    t.maxActivationDepth = std::max(t.maxActivationDepth, t.activations.size());
}

void leaveFunction()
{
    Trace& t = trace();
    if (!t.on || !t.inFixpoint || t.activations.empty())
        return;
    t.activations.pop_back();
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

void read(const ICFGNode* n)
{
    Trace& t = trace();
    if (!t.inFixpoint || !n || !t.materialize())
        return;
    t.dependOn(n->getId(), true);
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

void mark(const char* name)
{
    Trace& t = trace();
    if (t.on)
        t.marks.emplace_back(name, now());
}

void report()
{
    Trace& t = trace();
    if (!t.on)
        return;
    if (t.partialReported && !t.inFixpoint)
        SVFUtil::outs() << "AE_PAR_FINAL_REPORT\n";
    const double total = now();
    auto& out = SVFUtil::outs();
    out << "AE_PAR_MARKS total_s=" << total;
    for (const auto& [name, time] : t.marks)
        out << ' ' << name << '=' << time;
    out << '\n';
    const double w = t.work, u = t.unattributed;
    const double sd = t.spanData, sc = t.spanControl;
    out << "AE_PAR_TRACE fixpoint_s=" << t.fixpointSeconds << " work_s=" << w << " unattributed_s=" << u
        << " events=" << t.events << " reads=" << t.reads << " control_reads=" << t.controlReads
        << " activations=" << t.activationCount << " max_activation_depth=" << t.maxActivationDepth
        << " span_data_s=" << sd << " span_control_s=" << sc
        << " parallelism_data=" << (sd > 0 ? w / sd : 0) << " parallelism_control=" << (sc > 0 ? w / sc : 0)
        << '\n';
    // Greedy-schedule (Brent) guarantee with the unattributed time kept serial.
    out << "AE_PAR_BRENT";
    for (int p : {2, 4, 8, 16, 32, 64})
        out << " p" << p << "_data=" << (w + u) / (w / p + sd + u) << " p" << p << "_control="
            << (w + u) / (w / p + sc + u);
    out << " limit_data=" << (w + u) / (sd + u) << " limit_control=" << (w + u) / (sc + u) << '\n';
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
        out << "AE_PAR_HOT_NODE rank=" << i + 1 << " id=" << hot[i].second << " work_s=" << hot[i].first
            << " events=" << t.nodeEvents[hot[i].second] << " fun="
            << (n && n->getFun() ? n->getFun()->getName() : std::string("?"))
            << " stmts=" << (n ? n->getSVFStmts().size() : 0) << " loc=" << (n ? n->getSourceLoc() : std::string("?"))
            << '\n';
    }
    out << "AE_PAR_TOP_FUNCTIONS";
    for (std::size_t i = 0; i < funs.size() && i < 12; ++i)
        out << ' ' << (funs[i].second ? funs[i].second->getName() : std::string("<global>")) << '='
            << funs[i].first;
    out << '\n';
}
} // namespace partrace
} // namespace SVF
