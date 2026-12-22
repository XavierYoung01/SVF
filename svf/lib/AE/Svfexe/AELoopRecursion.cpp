//===- AELoopRecursion.cpp -- Loop / recursion handling for AE ---------//
//
//                     SVF: Static Value-Flow Analysis
//
// Copyright (C) <2013->  <Yulei Sui>
//

// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU Affero General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.

// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU Affero General Public License for more details.

// You should have received a copy of the GNU Affero General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.
//
//===----------------------------------------------------------------------===//
//
// Loop and recursion handling factored out of AbstractInterpretation.cpp.
// Contains:
//   * The widen/narrow fixpoint driver (handleLoopOrRecursion)
//   * The dense base cycle helpers (getFullCycleHeadState /
//     widenCycleState / narrowCycleState — semi-sparse overrides live in
//     SparseAbstractInterpretation.cpp)
//   * Recursion-specific helpers (isRecursiveFun, isRecursiveCallSite,
//     skipRecursiveCall, skipRecursionWithTop, shouldApplyNarrowing)
//

#include "AE/Svfexe/AEWTO.h"
#include "AE/Svfexe/AbstractInterpretation.h"
#include "AE/Svfexe/ReadCheck.h"
#include <atomic>
#include <optional>
#include <set>
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/PAG.h"
#include "Util/Options.h"
#include "WPA/Andersen.h"
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <mutex>
#include <vector>

namespace SVF
{
extern std::atomic<std::uint64_t> wpoBitsKeptGoing; // PreSchedule.cpp (AE_WPO_A)

namespace dug
{
bool on();
void visit(NodeID node);
} // namespace dug

// AE_PRE_LOOPSPAN (with AE_PRE_SPAN, one thread; diagnostic, Boss #7670): per loop head, its work (wall of all its
// runs, callees included), its span (head and loop machinery serial, plus each pass's DAG span), its span if every
// pass's DAG had no edges (each pass costs its longest task), and the components on each pass's critical path.
namespace loopspan
{
struct Row
{
    std::string fun;
    int depth = 1 << 30; // loops of the same thread enclosing a run (0: outermost)
    std::uint64_t runs = 0, passes = 0, criticalTasks = 0;
    double work = 0, span = 0, freeSpan = 0, headOwn = 0;
    std::vector<double> critical, total;
    std::vector<std::string> names;
};
static std::mutex mutex;
static std::map<std::uint32_t, Row> rows;
static thread_local int depth = 0;
struct Scope
{
    const ICFGCycleWTO* cycle;
    double start = 0, dagWall = 0, dagSpan = 0, dagMax = 0;
    std::uint64_t passes = 0, criticalTasks = 0;
    int myDepth = 0;
    std::vector<double> critical, total;
    std::vector<std::string> names;
    explicit Scope(const ICFGCycleWTO* c) : cycle(c)
    {
        if (!cycle)
            return;
        myDepth = depth++;
        start = pre::spanClock();
    }
    void pass(const pre::DagSpan& d)
    {
        ++passes;
        dagWall += d.wall;
        dagSpan += d.span;
        dagMax += d.maxTask;
        critical.resize(std::max(critical.size(), d.task.size()), 0);
        total.resize(critical.size(), 0);
        for (std::size_t i = 0; i < d.task.size(); ++i)
            total[i] += d.task[i];
        for (std::uint32_t i : d.critical)
            critical[i] += d.task[i];
        criticalTasks += d.critical.size();
    }
    ~Scope()
    {
        if (!cycle)
            return;
        --depth;
        const double wall = pre::spanClock() - start;
        std::lock_guard<std::mutex> guard(mutex);
        Row& row = rows[cycle->head()->getICFGNode()->getId()];
        if (row.names.empty())
        {
            row.fun = cycle->head()->getICFGNode()->getFun()->getName();
            row.names = names;
        }
        row.depth = std::min(row.depth, myDepth);
        ++row.runs;
        row.passes += passes;
        row.criticalTasks += criticalTasks;
        row.work += wall;
        row.headOwn += wall - dagWall;
        row.span += wall - dagWall + dagSpan;
        row.freeSpan += wall - dagWall + dagMax;
        row.critical.resize(std::max(row.critical.size(), critical.size()), 0);
        row.total.resize(row.critical.size(), 0);
        for (std::size_t i = 0; i < critical.size(); ++i)
        {
            row.critical[i] += critical[i];
            row.total[i] += total[i];
        }
    }
};
// Indirect calls with several targets: per call node, invocations, targets, wall, the sum of the targets' spans and
// the sum over invocations of the largest target span (the call's span if its targets ran at once).
struct IndirectRow
{
    std::string fun, slowest;
    std::size_t targets = 0;
    std::uint64_t invocations = 0;
    double wall = 0, span = 0, maxSpan = 0;
};
static std::map<std::uint32_t, IndirectRow> indirectRows;
void indirectSpanAdd(const CallICFGNode* call, std::size_t targets, double wall, double span, double maxSpan,
                     const std::string& slowest)
{
    std::lock_guard<std::mutex> guard(mutex);
    IndirectRow& row = indirectRows[call->getId()];
    row.fun = call->getFun()->getName();
    row.targets = std::max(row.targets, targets);
    ++row.invocations;
    row.wall += wall;
    row.span += span;
    row.maxSpan += maxSpan;
    if (!slowest.empty())
        row.slowest = slowest;
}
void report()
{
    if (!pre::loopSpanOn())
        return;
    {
        std::vector<std::pair<std::uint32_t, const IndirectRow*>> order;
        double wall = 0, span = 0, maxSpan = 0;
        for (const auto& [id, row] : indirectRows)
        {
            order.push_back({id, &row});
            wall += row.wall;
            span += row.span;
            maxSpan += row.maxSpan;
        }
        std::sort(order.begin(), order.end(), [](const auto& a, const auto& b)
        {
            const double ga = a.second->span - a.second->maxSpan, gb = b.second->span - b.second->maxSpan;
            return ga != gb ? ga > gb : a.first < b.first;
        });
        std::fprintf(stderr, "AE_PRE_LOOPSPAN indirect calls=%zu wall=%.3f targets_span=%.3f largest_target_span=%.3f "
                     "(multi-target indirect calls; targets run one after another)\n", order.size(), wall, span, maxSpan);
        for (std::size_t k = 0; k < order.size() && k < 10; ++k)
        {
            const IndirectRow& row = *order[k].second;
            std::fprintf(stderr, "AE_PRE_LOOPSPAN indirect call=%u fun=%s targets=%zu invocations=%llu wall=%.3f "
                         "targets_span=%.3f largest_target_span=%.3f slowest=%s\n", order[k].first, row.fun.c_str(),
                         row.targets, (unsigned long long)row.invocations, row.wall, row.span, row.maxSpan,
                         row.slowest.c_str());
        }
    }
    std::vector<std::pair<std::uint32_t, const Row*>> order;
    for (const auto& [head, row] : rows)
        order.push_back({head, &row});
    std::sort(order.begin(), order.end(), [](const auto& a, const auto& b)
    {
        return a.second->work != b.second->work ? a.second->work > b.second->work : a.first < b.first;
    });
    for (std::size_t k = 0; k < order.size() && k < 25; ++k)
    {
        const Row& row = *order[k].second;
        std::fprintf(stderr, "AE_PRE_LOOPSPAN loop fun=%s head=%u depth=%d runs=%llu passes=%llu comps=%zu work=%.3f "
                     "span=%.3f free_span=%.3f head_own=%.3f parallelism=%.2f free_parallelism=%.2f "
                     "critical_tasks_per_pass=%.1f\n", row.fun.c_str(), order[k].first, row.depth,
                     (unsigned long long)row.runs, (unsigned long long)row.passes, row.names.size(), row.work, row.span,
                     row.freeSpan, row.headOwn, row.span > 0 ? row.work / row.span : 0.0,
                     row.freeSpan > 0 ? row.work / row.freeSpan : 0.0,
                     row.passes ? double(row.criticalTasks) / double(row.passes) : 0.0);
        std::vector<std::size_t> idx;
        for (std::size_t i = 0; i < row.critical.size(); ++i)
            if (row.total[i] > 0)
                idx.push_back(i);
        std::sort(idx.begin(), idx.end(), [&](std::size_t a, std::size_t b)
        {
            return row.total[a] != row.total[b] ? row.total[a] > row.total[b] : a < b;
        });
        for (std::size_t j = 0; j < idx.size() && j < 5; ++j)
            std::fprintf(stderr, "AE_PRE_LOOPSPAN   comp=%zu %s total=%.3f on_critical=%.3f\n", idx[j],
                         idx[j] < row.names.size() ? row.names[idx[j]].c_str() : "?", row.total[idx[j]],
                         row.critical[idx[j]]);
    }
}
} // namespace loopspan
} // namespace SVF
using namespace SVF;
using namespace SVFUtil;

// =====================================================================
//  Recursion helpers
// =====================================================================

/// Check if a function is recursive (part of a call graph SCC)
bool AbstractInterpretation::isRecursiveFun(const FunObjVar* fun)
{
    return preAnalysis->getPointerAnalysis()->isInRecursion(fun);
}

/// TOP mode for recursive calls: skip the function body entirely and
/// conservatively set all reachable stores and the return value to TOP.
void AbstractInterpretation::skipRecursionWithTop(const CallICFGNode *callNode)
{
    const RetICFGNode *retNode = callNode->getRetICFGNode();

    // 1. Set return value to TOP
    if (retNode->getSVFStmts().size() > 0)
    {
        if (const RetPE *retPE = SVFUtil::dyn_cast<RetPE>(*retNode->getSVFStmts().begin()))
        {
            if (!retPE->getLHSVar()->isPointer() &&
                    !retPE->getLHSVar()->isConstDataOrAggDataButNotNullPtr())
                updateValue(retPE->getLHSVar(), SVF::Interval::top(), SVF::AddressSet::bottom(), callNode);
        }
    }

    // 2. Set all stores in callee's reachable BBs to TOP
    if (retNode->getOutEdges().size() > 1)
    {
        copyAbstractState(callNode, retNode);
        return;
    }
    for (const SVFBasicBlock* bb : callNode->getCalledFunction()->getReachableBBs())
    {
        for (const ICFGNode* node : bb->getICFGNodeList())
        {
            for (const SVFStmt* stmt : node->getSVFStmts())
            {
                if (const StoreStmt* store = SVFUtil::dyn_cast<StoreStmt>(stmt))
                {
                    const SVFVar* rhsVar = store->getRHSVar();
                    if (!rhsVar->isPointer() && !rhsVar->isConstDataOrAggDataButNotNullPtr())
                    {
                        const SVF::AddressSet addrs = getAddressSet(store->getLHSVar(), callNode);
                        if (addrs.isFinite())
                            for (SVF::Location location : addrs)
                                updateMemoryValue(location, SVF::Interval::top(), SVF::AddressSet::bottom(), callNode);
                    }
                }
            }
        }
    }

    // 3. Copy callNode's state to retNode
    copyAbstractState(callNode, retNode);
}

/// Check if caller and callee are in the same CallGraph SCC (i.e. a recursive
/// callsite)
bool AbstractInterpretation::isRecursiveCallSite(const CallICFGNode* callNode,
        const FunObjVar* callee)
{
    const FunObjVar* caller = callNode->getCaller();
    return preAnalysis->getPointerAnalysis()->inSameCallGraphSCC(caller,
            callee);
}

/// Skip recursive callsites (within SCC); entry calls from outside SCC are not
/// skipped
bool AbstractInterpretation::skipRecursiveCall(const CallICFGNode* callNode)
{
    // Direct calls only. An indirect call is never skipped whole: handleFunCall skips its same-SCC targets one by one
    // (Andersen's targets) and resumes the return site. Deciding on getCallee's first abstract target skipped the
    // call's other targets too (Boss #6185/#6202, regress wtoskip/first_target_skip).
    const FunObjVar* callee = callNode->getCalledFunction();
    if (!callee)
        return false;

    // Non-recursive function: never skip, always inline
    if (!isRecursiveFun(callee))
        return false;

    // For recursive functions, skip only recursive callsites (within same SCC).
    // Entry calls (from outside SCC) are not skipped - they are inlined so that
    // handleLoopOrRecursion() can analyze the function body.
    // This applies uniformly to all modes (TOP/WIDEN_ONLY/WIDEN_NARROW).
    return isRecursiveCallSite(callNode, callee);
}

/// Check if narrowing should be applied: always for regular loops,
/// mode-dependent for recursion
bool AbstractInterpretation::shouldApplyNarrowing(const FunObjVar* fun)
{
    // Non-recursive functions (regular loops): always apply narrowing. D-074 (owner, #6733): narrowing stays at the
    // dependence-SCC heads; AE_D074_NARROW=0 switches it off there.
    if (!isRecursiveFun(fun))
    {
        static const bool off = RelationalOptions::DepOrder() && std::getenv("AE_D074_NARROW") &&
                                std::string(std::getenv("AE_D074_NARROW")) == "0";
        return !off;
    }

    // Recursive functions: WIDEN_NARROW applies narrowing, WIDEN_ONLY does not
    // TOP mode exits early in handleLoopOrRecursion, so should not reach here
    switch (Options::HandleRecur())
    {
    case TOP:
        assert(false && "TOP mode should not reach narrowing phase for "
                        "recursive functions");
        return false;
    case WIDEN_ONLY:
        return false; // Skip narrowing for recursive functions
    case WIDEN_NARROW:
        return true; // Apply narrowing for recursive functions
    default:
        assert(false && "Unknown recursion handling mode");
        return false;
    }
}

std::unique_ptr<SVF::AbstractDomain> AbstractInterpretation::
cloneCycleHeadState(const ICFGCycleWTO* cycle)
{
    return cloneAbstractState(cycle->head()->getICFGNode());
}

// AE_LOOP_PROFILE (diagnostic): activations per function and iterations per
// cycle head, printed at exit.
namespace
{
struct LoopProfile
{
    struct Row
    {
        std::string fun;
        std::uint64_t runs = 0, iterations = 0, maxIterations = 0;
        std::uint64_t widenSteps = 0, addrGrowth = 0, newVars = 0, intervalGrowth = 0;
    };
    std::mutex lock;
    std::map<SVF::NodeID, Row> heads;
    std::map<std::string, std::uint64_t> activations;
    ~LoopProfile()
    {
        if (heads.empty() && activations.empty())
            return;
        std::vector<std::pair<std::string, std::uint64_t>> funs(activations.begin(), activations.end());
        std::sort(funs.begin(), funs.end(), [](const auto& a, const auto& b) { return a.second > b.second; });
        // AE_LOOP_PROFILE=2 prints every function, else the 25 most activated.
        const char* level = std::getenv("AE_LOOP_PROFILE");
        const std::size_t shown = level && std::strcmp(level, "2") == 0 ? funs.size() : 25;
        for (std::size_t i = 0; i < funs.size() && i < shown; ++i)
            std::fprintf(stderr, "AE_LOOP_PROFILE fun %s activations=%llu\n", funs[i].first.c_str(),
                         (unsigned long long)funs[i].second);
        std::vector<std::pair<SVF::NodeID, Row>> rows(heads.begin(), heads.end());
        std::sort(rows.begin(), rows.end(), [](const auto& a, const auto& b) { return a.second.iterations > b.second.iterations; });
        std::uint64_t total = 0;
        for (const auto& row : rows)
            total += row.second.iterations;
        std::fprintf(stderr, "AE_LOOP_PROFILE heads=%zu iterations=%llu\n", rows.size(), (unsigned long long)total);
        for (std::size_t i = 0; i < rows.size() && i < 40; ++i)
        {
            const Row& r = rows[i].second;
            std::fprintf(stderr, "AE_LOOP_PROFILE head %u %s runs=%llu iterations=%llu max=%llu widen=%llu addr_growth=%llu new_vars=%llu interval_growth=%llu\n",
                         rows[i].first, r.fun.c_str(), (unsigned long long)r.runs, (unsigned long long)r.iterations,
                         (unsigned long long)r.maxIterations, (unsigned long long)r.widenSteps,
                         (unsigned long long)r.addrGrowth, (unsigned long long)r.newVars,
                         (unsigned long long)r.intervalGrowth);
        }
    }
};
LoopProfile& loopProfile()
{
    static LoopProfile profile;
    return profile;
}
bool loopProfileOn()
{
    static const bool on = std::getenv("AE_LOOP_PROFILE") != nullptr;
    return on;
}
} // namespace

namespace SVF
{
void aeLoopProfileActivation(const FunObjVar* fun)
{
    if (!loopProfileOn())
        return;
    std::lock_guard<std::mutex> guard(loopProfile().lock);
    ++loopProfile().activations[fun->getName()];
}
} // namespace SVF

bool AbstractInterpretation::widenCycleState(
    const SVF::AbstractDomain& previous,
    const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const State& previousDense = static_cast<const State&>(previous);
    const State& currentDense = static_cast<const State&>(current);
    State next = previousDense;
    const ICFGNode* head = cycle->head()->getICFGNode();
    if (RelationalOptions::WidenLoopValues())
    {
        // The product widening joins both initialization guards, addresses
        // and lifetimes, and widens the numerical payload.
        next.widenWith(currentDense);
        widenGrowingAddresses(previousDense, next);
        const bool fixpoint = next.isIdenticalTo(previousDense);
        abstractTrace_.insert_or_assign(head, std::move(next));
        return fixpoint;
    }
    for (SVF::Variable variable : previousDense.initializedVariables())
    {
        SVF::Interval value = previousDense.interval(variable);
        const SVF::Interval incoming = currentDense.interval(variable);
        if (!value.isBottom() && !incoming.isBottom())
        {
            value.widenWith(incoming);
            next.setInterval(variable, value);
        }
    }
    // AE_WIDEN_ADDR (experiment, not a v2.2 change): join address sets and
    // variables first seen in the current iteration, so the fixpoint test
    // sees address growth. Address sets are finite over objects and fields.
    static const bool widenAddresses = std::getenv("AE_WIDEN_ADDR") != nullptr;
    std::uint64_t addrGrowth = 0, newVars = 0;
    if (widenAddresses)
        for (SVF::Variable variable : currentDense.initializedVariables())
        {
            if (!previousDense.hasValue(variable))
            {
                next.joinValueFrom(variable, currentDense, variable);
                ++newVars;
                continue;
            }
            const SVF::AddressSet incoming = currentDense.addressSet(variable);
            if (incoming.isBottom())
                continue;
            SVF::AddressSet joined = previousDense.addressSet(variable);
            joined.joinWith(incoming);
            if (!(joined == previousDense.addressSet(variable)))
            {
                next.setAddressSet(variable, joined);
                ++addrGrowth;
            }
        }
    if (loopProfileOn())
    {
        std::uint64_t intervalGrowth = 0;
        for (SVF::Variable variable : previousDense.initializedVariables())
            if (!(next.interval(variable) == previousDense.interval(variable)))
                ++intervalGrowth;
        std::lock_guard<std::mutex> guard(loopProfile().lock);
        LoopProfile::Row& row = loopProfile().heads[cycle->head()->getICFGNode()->getId()];
        ++row.widenSteps;
        row.addrGrowth += addrGrowth;
        row.newVars += newVars;
        row.intervalGrowth += intervalGrowth;
    }

    const bool fixpoint =
        equivalentValues(next, previousDense);
    abstractTrace_.insert_or_assign(head, std::move(next));
    return fixpoint;
}

thread_local AbstractInterpretation::LoopAddressGrowth* AbstractInterpretation::loopAddressGrowth_ = nullptr;

void AbstractInterpretation::widenGrowingAddresses(const State& previous, State& joined)
{
    const u32_t threshold = RelationalOptions::LoopAddressGrowth();
    if (!loopAddressGrowth_ || !threshold || joined.isBottom())
        return;
    for (Variable variable : joined.addresses().nonDefaultVariables())
    {
        AddressSet addresses = joined.addressSet(variable);
        if (addresses.isBottom() || !addresses.isFinite() ||
                addresses.isSubsetOf(previous.addressSet(variable)))
            continue;
        auto& steps = loopAddressGrowth_->steps[variable];
        if (steps < threshold && ++steps < threshold)
            continue;
        const size_t before = addresses.size();
        std::set<NodeID> bases;
        for (Location location : addresses)
            if (const auto* object = objectAt(location))
                if (const auto* base = svfir->getBaseObject(object->getId());
                        base && !base->isBlackHoleObj())
                    bases.insert(base->getId());
        for (NodeID id : bases)
        {
            const auto* base = svfir->getBaseObject(id);
            const auto fieldLimit = base->getMaxFieldOffsetLimit();
            if (fieldLimit == 0)
                continue;
            const auto lastField = std::min(fieldLimit - 1, Options::MaxFieldLimit());
            for (u64_t field = 0; field <= lastField; ++field)
                addresses.insert(locationOf(svfir->getObjVar(svfir->getGepObjVar(base, field))));
        }
        if (addresses.size() != before)
        {
            // Keep the joined initialization guard for this payload.
            joined.addresses().assign(variable, std::move(addresses));
            ++loopAddressGrowth_->widened;
        }
    }
}

bool AbstractInterpretation::narrowCycleState(
    const SVF::AbstractDomain& previous,
    const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const ICFGNode* head = cycle->head()->getICFGNode();
    if (!shouldApplyNarrowing(head->getFun()))
        return true;
    const State& previousDense = static_cast<const State&>(previous);
    const State& currentDense = static_cast<const State&>(current);
    const bool allFacets = RelationalOptions::WidenLoopValues();
    State next = previousDense;
    const auto variables = allFacets ? previousDense.numerical().supportVariables()
                                     : previousDense.initializedVariables();
    for (SVF::Variable variable : variables)
    {
        const SVF::Interval value = previousDense.interval(variable);
        const SVF::Interval incoming = currentDense.interval(variable);
        if (!value.isBottom() && !incoming.isBottom())
        {
            const Interval narrowed(value.lower().isFinite() ? value.lower() : incoming.lower(),
                                    value.upper().isFinite() ? value.upper() : incoming.upper());
            if (allFacets)
                next.numerical().assignBound(variable, narrowed);
            else
                next.setInterval(variable, narrowed);
        }
    }
    const bool fixpoint = allFacets ? next.isIdenticalTo(previousDense)
                                   : equivalentValues(next, previousDense);
    if (!fixpoint)
        abstractTrace_.insert_or_assign(head, std::move(next));
    return fixpoint;
}

// =====================================================================
//  Cycle / recursion driver
//
//  Handle a WTO cycle (loop or recursive function) using widening /
//  narrowing iteration.  Widening at cycle head ensures termination.
//
//  == What is being widened ==
//  The abstract state at the cycle head node, which includes:
//  - Variable values (intervals) that may change across loop iterations
//  - For example, a loop counter `i` starting at 0 and incrementing
//    each iteration
//
//  == Regular loops (non-recursive functions) ==
//  All modes (TOP/WIDEN_ONLY/WIDEN_NARROW) behave the same for regular
//  loops:
//   1. Widening phase: iterate until the cycle head state stabilizes
//      Example: for(i=0; i<100; i++)  ->  i widens to [0, +inf]
//   2. Narrowing phase: refine the over-approximation from widening
//      Example: [0, +inf] narrows to [0, 100] using loop condition
//
//  == Recursive function cycles ==
//  Behavior depends on Options::HandleRecur():
//
//  - TOP:           skip body entirely, set return + reachable stores
//                   to TOP (most conservative, fastest)
//  - WIDEN_ONLY:    widening only, no narrowing
//                     factorial(5) -> [10000, +inf]
//  - WIDEN_NARROW:  widening + narrowing
//                     factorial(5) -> [10000, 10000]
//
//  == Semi-sparse note ==
//  In semi-sparse mode ValVars live at their def-sites and do not flow
//  through cycle_head's merge.  The cycle helpers in
//  Native sparse implementations gather them into the cycle head
//  snapshot and scatter them back after each widen/narrow step so the
//  fixpoint can observe ValVar growth across iterations.
// =====================================================================

unsigned AbstractInterpretation::cycleHeadDifference(const SVF::AbstractDomain& left,
        const SVF::AbstractDomain& right) const
{
    return equivalentValues(static_cast<const State&>(left), static_cast<const State&>(right)) ? 0u : 1u;
}

namespace
{
// -ae-loop-skip-check and -ae-loop-skip-repeat counters, printed at exit.
// Classes of the repeat pass's merged head C' against the skip's input C and
// the widened head W (Reviewer #3462): above = C' not below C (whole state,
// incomparable included); replay = C' not below W (a would-be widenOnReplay);
// below = C' strictly below C. The gate fails on above or replay among the
// loops the guard lets skip.
struct LoopSkipStats
{
    // Atomic: paper 2's pre-scheduled runtime handles loops on several threads.
    using Count = std::atomic<u64_t>;
    Count checked{0}, above{0}, replay{0}, below{0};
    Count guardedChecked{0}, guardedAbove{0}, guardedReplay{0}, guardedBelow{0}, printed{0};
    // Cases the comparison on the stored address maps classed differently
    // (above, replay or below there, not here): paged/small layout artifacts.
    Count artifactAbove{0}, artifactReplay{0}, artifactBelow{0};
    Count guardedArtifactAbove{0}, guardedArtifactReplay{0}, guardedArtifactBelow{0};
    Count candidates{0}, skipped{0}, refusedGeneration{0}, refusedGep{0}, refusedGrowth{0},
          refusedEntries{0}, refusedInner{0}, refusedNoStamp{0};
    std::atomic<bool> repeatOn{false};
    ~LoopSkipStats()
    {
        // Static destruction order across files is unspecified, so no option read here.
        if (checked.load())
            std::cerr << "AE_LOOP_SKIP_CHECK checked=" << checked.load() << " above=" << above.load() << " replay=" << replay.load()
                      << " below=" << below.load() << " guarded_checked=" << guardedChecked.load()
                      << " guarded_above=" << guardedAbove.load() << " guarded_replay=" << guardedReplay.load()
                      << " guarded_below=" << guardedBelow.load() << " artifact_above=" << artifactAbove.load()
                      << " artifact_replay=" << artifactReplay.load() << " artifact_below=" << artifactBelow.load()
                      << " guarded_artifact_above=" << guardedArtifactAbove.load()
                      << " guarded_artifact_replay=" << guardedArtifactReplay.load()
                      << " guarded_artifact_below=" << guardedArtifactBelow.load() << "\n";
        if (candidates.load())
            std::cerr << "AE_LOOP_SKIP_GUARD candidates=" << candidates.load() << " skipped=" << skipped.load()
                      << " refused_generation=" << refusedGeneration.load() << " refused_gep=" << refusedGep.load()
                      << " refused_growth=" << refusedGrowth.load() << " refused_entries=" << refusedEntries.load()
                      << " refused_inner=" << refusedInner.load() << " refused_no_stamp=" << refusedNoStamp.load()
                      << " repeat=" << repeatOn.load() << "\n";
    }
} loopSkipStats;
}

// The heads of the cycles nested in a loop body, at any depth.
static void innerHeads(const ICFGCycleWTO* cycle, std::vector<const ICFGNode*>& heads)
{
    for (const ICFGWTOComp* comp : cycle->getWTOComponents())
        if (const auto* inner = SVFUtil::dyn_cast<ICFGCycleWTO>(comp))
        {
            heads.push_back(inner->head()->getICFGNode());
            innerHeads(inner, heads);
        }
}

static void loopNodes(const ICFGWTOComp* comp, std::vector<const ICFGNode*>& nodes)
{
    if (const auto* singleton = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp))
    {
        nodes.push_back(singleton->getICFGNode());
        return;
    }
    const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(comp);
    nodes.push_back(cycle->head()->getICFGNode());
    for (const ICFGWTOComp* child : cycle->getWTOComponents())
        loopNodes(child, nodes);
}

AbstractInterpretation::LoopPassStamp AbstractInterpretation::loopPassStamp() const
{
    LoopPassStamp stamp;
    stamp.generation = summaryGeneration();
    for (const auto& detector : detectors)
        if (const auto* overflow = SVFUtil::dyn_cast<BufOverflowDetector>(detector.get()))
            stamp.gep = overflow->gepOffsetRevision();
    if (loopAddressGrowth_)
    {
        stamp.steps = loopAddressGrowth_->steps;
        stamp.widened = loopAddressGrowth_->widened;
    }
    // AE_DET_STRICT (Boss #7819): every thread increments the entry counter, so above one thread other tasks'
    // calls could refuse a skip that one thread takes. The guard's other inputs are constant during the phase or
    // belong to this loop's task; without the counter it decides the same way at every thread count.
    stamp.entries = detStrict() ? 0 : entryChanges_.load(std::memory_order_relaxed);
    return stamp;
}

void AbstractInterpretation::handleLoopOrRecursion(const ICFGCycleWTO* cycle, const CallICFGNode* caller)
{
    const ICFGNode* cycle_head = cycle->head()->getICFGNode();

    // TOP mode for recursive function cycles: set all stores and return value to TOP
    if (Options::HandleRecur() == TOP && isRecursiveFun(cycle_head->getFun()))
    {
        if (caller)
            skipRecursionWithTop(caller);
        return;
    }

    // D-074 item 8: an outermost dependence SCC runs as one priority worklist (AE_D074_NESTED=1: the nested runner).
    static const bool nested = std::getenv("AE_D074_NESTED") && std::string(std::getenv("AE_D074_NESTED")) == "1";
    if (!nested)
        if (const auto plan = d074Plans_.find(cycle); plan != d074Plans_.end())
        {
            d074RunScc(cycle, plan->second);
            return;
        }

    // AE_PRE_LOOPSPAN (diagnostic, Boss #7670): this run's work, its passes' spans and critical paths.
    loopspan::Scope loopSpan(pre::loopSpanOn() && pre::inPhase() ? cycle : nullptr);

    // AE_WPO_A (c′): this head's carried edge bits, evaluated after its merge in every pass; the previous pass's,
    // for the stop test; dropped when the loop run ends.
    std::vector<char> wpoBits, wpoPrevBits;
    bool wpoHaveBits = false;
    struct WpoDone
    {
        AbstractInterpretation* self;
        const ICFGNode* head;
        ~WpoDone()
        {
            if (wpoA())
                self->wpoHeadDone(head);
        }
    } wpoDone{this, cycle_head};

    bool increasing = true;
    bool widenOnReplay = false;
    const u32_t widenDelay = Options::WidenDelay();
    LoopAddressGrowth growth;
    struct RestoreGrowth
    {
        LoopAddressGrowth*& current;
        LoopAddressGrowth* saved;
        ~RestoreGrowth() { current = saved; }
    } restore{loopAddressGrowth_, loopAddressGrowth_};
    loopAddressGrowth_ = &growth;
    // A relational body may consume pack state outside the head snapshot.
    // -ae-loop-skip-check (measurement only): run the pass the skip would drop
    // and compare its merged head M_{k+1} with the skip's narrowing input M_k.
    // v2.4.1 guard (Boss #3438, Reviewer #3435): the skip assumes a pass from
    // the same head reproduces its back edge. It is taken only if the pass
    // that produced C moved none of the layout generation, the GEP-offset
    // revision, this loop's address-growth table and the entry-change counter.
    const bool skipCheck = Options::LoopSkipCheck() && !RelationalOptions::Enabled();
    const bool skipRepeat = Options::LoopSkipRepeat() && !RelationalOptions::Enabled() && !skipCheck;
    std::unique_ptr<SVF::AbstractDomain> skippedInput, skippedWidened;
    bool skippedGuarded = false;
    std::vector<std::pair<const ICFGNode*, State>> skippedNodes;
    std::optional<LoopPassStamp> passStart;
    std::optional<LoopPassStamp> passEnd;
    // A nested loop is re-seeded each pass from the back edge its last run
    // left, and its widening and narrowing depend on that seed: the guard
    // also requires every nested head to end the pass as it began it.
    std::vector<const ICFGNode*> nestedHeads;
    if (skipRepeat || skipCheck)
        innerHeads(cycle, nestedHeads);
    std::vector<std::optional<State>> nestedStart;
    bool nestedSame = false;
    const auto nestedStates = [&]()
    {
        std::vector<std::optional<State>> states;
        states.reserve(nestedHeads.size());
        for (const ICFGNode* node : nestedHeads)
        {
            const auto t = std::as_const(abstractTrace_).find(node);
            states.push_back(t == abstractTrace_.end() ? std::nullopt : std::optional<State>(t->second));
        }
        return states;
    };
    std::unique_ptr<SVF::AbstractDomain> previous;
    const bool dependenceCycle = d074Cycles_.count(cycle) != 0;
    const auto runBody = [&]()
    {
        if (pre::inPhase())
        {
            const PreList& list = preList(cycle);
            const ComponentContext base = callContext();
            const ActTask actTask = actTaskCapture();
            if (loopSpan.cycle)
            {
                if (loopSpan.names.empty())
                    for (const ICFGWTOComp* comp : list.comps)
                    {
                        if (const auto* inner = SVFUtil::dyn_cast<ICFGCycleWTO>(comp))
                        {
                            loopSpan.names.push_back("loop@" + std::to_string(inner->head()->getICFGNode()->getId()));
                            continue;
                        }
                        const ICFGNode* node = SVFUtil::cast<ICFGSingletonWTO>(comp)->getICFGNode();
                        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
                            loopSpan.names.push_back("call@" + std::to_string(node->getId()) + ":" +
                                                     (call->getCalledFunction() ? call->getCalledFunction()->getName()
                                                      : std::string("indirect")));
                        else
                            loopSpan.names.push_back("node@" + std::to_string(node->getId()));
                    }
                pre::markLoopPass();
            }
            pre::run(list.dag, [&](std::uint32_t index)
            {
                ActTaskScope task(actTask);
                ContextScope scope(base);
                KeyScope keys(list.keyReads[index], list.keyAdds[index]);
                AccessScope access(list, index);
                pre::KindScope kindScope(SVFUtil::isa<ICFGCycleWTO>(list.comps[index]) ? 2 :
                                         SVFUtil::isa<CallICFGNode>(SVFUtil::cast<ICFGSingletonWTO>(list.comps[index])->getICFGNode()) ? 1 : 0);
                handleWTOComponent(list.comps[index], caller);
            });
            if (loopSpan.cycle && list.dag.n > 0)
                loopSpan.pass(pre::lastDagSpan());
        }
        else
            for (const ICFGWTOComp* comp : cycle->getWTOComponents())
                handleWTOComponent(comp, caller);
    };
    u32_t iterations = 0;
    struct ProfileRun
    {
        const ICFGNode* head;
        u32_t& iterations;
        ~ProfileRun()
        {
            if (!loopProfileOn())
                return;
            std::lock_guard<std::mutex> guard(loopProfile().lock);
            LoopProfile::Row& row = loopProfile().heads[head->getId()];
            row.fun = head->getFun()->getName();
            ++row.runs;
            row.iterations += iterations;
            row.maxIterations = std::max<std::uint64_t>(row.maxIterations, iterations);
        }
    } profileRun{cycle_head, iterations};
    for (u32_t iteration = 0;; ++iteration)
    {
        ++iterations;
        if (passStart)
        {
            passEnd = loopPassStamp();
            nestedSame = true;
            const auto now = nestedStates();
            for (std::size_t i = 0; i < now.size() && nestedSame; ++i)
                nestedSame = now[i].has_value() == nestedStart[i].has_value() &&
                             (!now[i] || now[i]->isIdenticalTo(*nestedStart[i]));
        }
        if (dug::on())
            dug::visit(cycle_head->getId());
        if (mergeStatesFromPredecessors(cycle_head))
            handleICFGNode(cycle_head);
        // D-074: a dependence-graph cycle runs before its head is reached (its inputs gate it, D3). The body is
        // acyclic once the head's in-edges are cut, so a pass after which the head is still unreached is stable.
        if (dependenceCycle && !hasAbsState(cycle_head))
        {
            if (iteration > 0)
                break;
            runBody();
            continue;
        }

        // AE_READ_CHECK: the iteration's snapshots and comparisons read for
        // the head (ReadCheck.h); the body's transfers below read for their nodes.
        std::optional<readcheck::HeadScope> atHead(std::in_place, cycle_head);
        // AE_WPO_A (c′): the head evaluates the CD edges its body reads from it, on the previous pass's states.
        bool wpoChanged = false;
        if (wpoA())
        {
            wpoBits = wpoHeadStep(cycle_head);
            wpoChanged = wpoHaveBits && wpoBits != wpoPrevBits;
            wpoPrevBits = wpoBits;
            wpoHaveBits = true;
        }
        if (skippedInput)
        {
            // The pass the skip drops has just run; compare its merged head C'
            // with C (the skip's narrowing input) and W (the widened head).
            auto again = cloneCycleHeadState(cycle);
            // AddressDomain's order check needs both maps paged, or the left
            // one paged, and a map stays paged after shrinking below the page
            // threshold. Rebuild each address map from its entries so that
            // the comparison depends on the entries alone (check only).
            const auto canonical = [](const State& state)
            {
                State copy = state;
                const SVF::AddressDomain& addresses = state.addresses();
                if (addresses.isBottom())
                    return copy;
                SVF::AddressDomain rebuilt = SVF::AddressDomain::top(addresses.setStorage());
                for (SVF::Variable variable : addresses.nonDefaultVariables())
                    rebuilt.assign(variable, addresses.addressSet(variable));
                copy.addresses() = std::move(rebuilt);
                return copy;
            };
            const auto& storedC = static_cast<const State&>(*skippedInput);
            const auto& storedW = static_cast<const State&>(*skippedWidened);
            const auto& storedNext = static_cast<const State&>(*again);
            const bool storedAbove = storedNext.isSubsetOf(storedC) != CheckResult::True;
            const bool storedReplay = storedNext.isSubsetOf(storedW) != CheckResult::True;
            const bool storedBelow = !storedAbove && !storedNext.isIdenticalTo(storedC);
            const State c = canonical(storedC);
            const State w = canonical(storedW);
            const State next = canonical(storedNext);
            const bool above = next.isSubsetOf(c) != CheckResult::True;
            const bool replay = next.isSubsetOf(w) != CheckResult::True;
            const bool below = !above && !next.isIdenticalTo(c);
            const bool artifactAbove = storedAbove && !above;
            const bool artifactReplay = storedReplay && !replay;
            const bool artifactBelow = storedBelow && !below;
            loopSkipStats.artifactAbove += artifactAbove;
            loopSkipStats.artifactReplay += artifactReplay;
            loopSkipStats.artifactBelow += artifactBelow;
            ++loopSkipStats.checked;
            loopSkipStats.above += above;
            loopSkipStats.replay += replay;
            loopSkipStats.below += below;
            if (skippedGuarded)
            {
                ++loopSkipStats.guardedChecked;
                loopSkipStats.guardedAbove += above;
                loopSkipStats.guardedReplay += replay;
                loopSkipStats.guardedBelow += below;
                loopSkipStats.guardedArtifactAbove += artifactAbove;
                loopSkipStats.guardedArtifactReplay += artifactReplay;
                loopSkipStats.guardedArtifactBelow += artifactBelow;
            }
            if ((above || replay || below || storedAbove || storedReplay || storedBelow) &&
                    loopSkipStats.printed++ < 200)
                std::cerr << "AE_LOOP_SKIP_DIFF fun=" << cycle_head->getFun()->getName()
                          << " head=" << cycle_head->getId() << " guarded=" << skippedGuarded
                          << " above=" << above << " replay=" << replay << " below=" << below
                          << " stored_above=" << storedAbove << " stored_replay=" << storedReplay
                          << " stored_below=" << storedBelow << " "
                          << cycle_head->getSourceLoc() << "\n";
            // AE_LOOP_SKIP_DIFF_VARS: the variables whose interval, address
            // set or initialization differs between C and C'.
            static const bool diffVars = std::getenv("AE_LOOP_SKIP_DIFF_VARS") != nullptr;
            if (diffVars && (above || replay || below || storedAbove || storedReplay || storedBelow))
            {
                std::size_t innerLoops = 0;
                for (const ICFGWTOComp* comp : cycle->getWTOComponents())
                    innerLoops += SVFUtil::isa<ICFGCycleWTO>(comp);
                int shown = 0;
                for (const auto& [node, before] : skippedNodes)
                {
                    const auto t = std::as_const(abstractTrace_).find(node);
                    if (t == abstractTrace_.end() || t->second.isIdenticalTo(before) || shown >= 4)
                        continue;
                    ++shown;
                    std::cerr << "AE_LOOP_SKIP_DIFF_NODE head=" << cycle_head->getId() << " node=" << node->getId()
                              << " fun=" << node->getFun()->getName()
                              << " pass2_below=" << (t->second.isSubsetOf(before) == CheckResult::True)
                              << " pass2_above=" << (before.isSubsetOf(t->second) == CheckResult::True) << " "
                              << node->toString().substr(0, 160) << "\n";
                }
                const auto same = [](const SVF::AbstractDomain& left, const SVF::AbstractDomain& right)
                {
                    return left.isEquivalentTo(right) == CheckResult::True;
                };
                std::cerr << "AE_LOOP_SKIP_DIFF_LOOP head=" << cycle_head->getId()
                          << " inner_loops=" << innerLoops << " c_eq_w=" << c.isIdenticalTo(w)
                          << " same_numerical=" << same(c.numerical(), next.numerical())
                          << " same_addresses=" << same(c.addresses(), next.addresses())
                          << " same_lifetimes=" << same(c.lifetimes(), next.lifetimes())
                          << " same_num_init=" << same(c.numericalInitialization(), next.numericalInitialization())
                          << " same_addr_init=" << same(c.addressInitialization(), next.addressInitialization())
                          << " walk_markers=" << c.hasWalkMarkers() << next.hasWalkMarkers();
                // Address entries by variable: counts, explicit Top entries,
                // whether every entry agrees on both sides, and the address
                // order on the stored maps and on the rebuilt ones.
                {
                    const auto cVars = c.addresses().nonDefaultVariables();
                    const auto nVars = next.addresses().nonDefaultVariables();
                    std::size_t cTop = 0, nTop = 0;
                    bool byVar = true;
                    for (SVF::Variable variable : cVars)
                    {
                        cTop += c.addresses().addressSet(variable).isTop();
                        byVar = byVar && c.addresses().addressSet(variable) == next.addresses().addressSet(variable);
                    }
                    for (SVF::Variable variable : nVars)
                    {
                        nTop += next.addresses().addressSet(variable).isTop();
                        byVar = byVar && c.addresses().addressSet(variable) == next.addresses().addressSet(variable);
                    }
                    std::cerr << " addr_entries=" << cVars.size() << "/" << nVars.size() << " addr_top_entries=" << cTop
                              << "/" << nTop << " addr_equal_by_var=" << byVar
                              << " stored_addr_c_le_next="
                              << (storedC.addresses().isSubsetOf(storedNext.addresses()) == CheckResult::True)
                              << " stored_addr_next_le_c="
                              << (storedNext.addresses().isSubsetOf(storedC.addresses()) == CheckResult::True)
                              << " addr_c_le_next=" << (c.addresses().isSubsetOf(next.addresses()) == CheckResult::True)
                              << " addr_next_le_c=" << (next.addresses().isSubsetOf(c.addresses()) == CheckResult::True);
                }
                std::cerr << "\n";
                std::set<std::uint32_t> seen;
                std::vector<SVF::Variable> variables = c.initializedVariables();
                for (SVF::Variable variable : next.initializedVariables())
                    variables.push_back(variable);
                for (SVF::Variable variable : c.addresses().nonDefaultVariables())
                    variables.push_back(variable);
                for (SVF::Variable variable : next.addresses().nonDefaultVariables())
                    variables.push_back(variable);
                for (SVF::Variable variable : variables)
                {
                    if (!seen.insert(variable.id()).second)
                        continue;
                    const bool sameInterval = c.interval(variable) == next.interval(variable);
                    const bool sameAddresses = c.addressSet(variable) == next.addressSet(variable);
                    if (sameInterval && sameAddresses)
                        continue;
                    std::cerr << "AE_LOOP_SKIP_DIFF_VAR head=" << cycle_head->getId() << " var=" << variable.id()
                              << " c=" << c.interval(variable).toString() << " next="
                              << next.interval(variable).toString() << " c_addrs=" << c.addressSet(variable).size()
                              << " next_addrs=" << next.addressSet(variable).size()
                              << " w_addrs=" << w.addressSet(variable).size() << "\n";
                }
            }
            skippedInput.reset();
            skippedWidened.reset();
        }
        auto current = cloneCycleHeadState(cycle);
        if (!previous || iteration < widenDelay)
            previous = std::move(current);
        else if (increasing)
        {
            // Widening may consume current's pack snapshot.
            std::unique_ptr<SVF::AbstractDomain> merged;
            if (skipRepeat || skipCheck)
                merged = cloneCycleHeadState(cycle);
            // AE_WPO_A (c′): a carried edge that changed keeps the loop going.
            const bool widenStable = widenCycleState(*previous, *current, cycle);
            if (widenStable && wpoChanged)
                ++wpoBitsKeptGoing;
            if (widenStable && !wpoChanged)
            {
                increasing = false;
                // The previous body pass ran with the same widened head.
                // Use its back-edge merge for the first narrowing step, if
                // that pass read no state it could itself have grown.
                bool guarded = false;
                if (skipRepeat || skipCheck)
                {
                    ++loopSkipStats.candidates;
                    if (skipRepeat)
                        loopSkipStats.repeatOn = true;
                    if (!passStart || !passEnd)
                        ++loopSkipStats.refusedNoStamp;
                    else if (passStart->generation != passEnd->generation)
                        ++loopSkipStats.refusedGeneration;
                    else if (passStart->gep != passEnd->gep)
                        ++loopSkipStats.refusedGep;
                    else if (passStart->steps != passEnd->steps || passStart->widened != passEnd->widened)
                        ++loopSkipStats.refusedGrowth;
                    else if (passStart->entries != passEnd->entries)
                        ++loopSkipStats.refusedEntries;
                    else if (!nestedSame)
                        ++loopSkipStats.refusedInner;
                    else
                        guarded = true;
                }
                if (skipCheck && std::getenv("AE_LOOP_SKIP_DIFF_VARS"))
                {
                    // The body's node states left by the pass that produced C.
                    skippedNodes.clear();
                    std::vector<const ICFGNode*> nodes;
                    for (const ICFGWTOComp* comp : cycle->getWTOComponents())
                        loopNodes(comp, nodes);
                    for (const ICFGNode* node : nodes)
                        if (const auto t = std::as_const(abstractTrace_).find(node); t != abstractTrace_.end())
                            skippedNodes.emplace_back(node, t->second);
                }
                if (skipCheck)
                {
                    skippedInput = std::move(merged);
                    skippedWidened = cloneCycleHeadState(cycle);
                    skippedGuarded = guarded;
                }
                if (skipRepeat && guarded)
                {
                    ++loopSkipStats.skipped;
                    previous = cloneCycleHeadState(cycle);
                    if (narrowCycleState(*previous, *merged, cycle))
                    {
                        // Exits read the merged head on a stable narrowing.
                        // The head runs as at the top of an iteration, outside
                        // the read check's head scope (a call head's callee
                        // reads count against their own nodes).
                        atHead.reset();
                        if (mergeStatesFromPredecessors(cycle_head))
                            handleICFGNode(cycle_head);
                        break;
                    }
                }
            }
            previous = cloneCycleHeadState(cycle);
        }
        else
        {
            // Switch the entire product back to widening if replay grows any
            // Box facet. Virtual dispatch also widens the relational packs.
            if (RelationalOptions::WidenLoopValues() && !widenOnReplay)
                widenOnReplay = current->isSubsetOf(*previous) != CheckResult::True;
            const bool stable = widenOnReplay ? widenCycleState(*previous, *current, cycle)
                                             : narrowCycleState(*previous, *current, cycle);
            if (stable && wpoChanged)
                ++wpoBitsKeptGoing;
            if (stable && !wpoChanged)
            {
                if (std::getenv("AE_LOOP_PROFILE"))
                    SVFUtil::outs() << "AE_LOOP_PROFILE head=" << cycle_head->getId()
                                    << " function=" << cycle_head->getFun()->getName()
                                    << " iterations=" << iteration + 1
                                    << " widened=" << growth.widened
                                    << " replay_widen=" << (widenOnReplay ? 1 : 0) << '\n';
                break;
            }
            previous = cloneCycleHeadState(cycle);
        }
        atHead.reset();

        if (skipRepeat || skipCheck)
        {
            passStart = loopPassStamp();
            nestedStart = nestedStates();
        }
        passEnd.reset();
        runBody();
    }
}
