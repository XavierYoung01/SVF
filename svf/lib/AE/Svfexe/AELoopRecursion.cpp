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
#include <optional>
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
    const FunObjVar* callee = getCallee(callNode);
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
    // Non-recursive functions (regular loops): always apply narrowing
    if (!isRecursiveFun(fun))
        return true;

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
    const bool skipRepeat = Options::LoopSkipRepeat() && !RelationalOptions::Enabled();
    std::unique_ptr<SVF::AbstractDomain> previous;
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
        if (mergeStatesFromPredecessors(cycle_head))
            handleICFGNode(cycle_head);

        // AE_READ_CHECK: the iteration's snapshots and comparisons read for
        // the head (ReadCheck.h); the body's transfers below read for their nodes.
        std::optional<readcheck::HeadScope> atHead(std::in_place, cycle_head);
        auto current = cloneCycleHeadState(cycle);
        if (!previous || iteration < widenDelay)
            previous = std::move(current);
        else if (increasing)
        {
            // Widening may consume current's pack snapshot.
            std::unique_ptr<SVF::AbstractDomain> merged;
            if (skipRepeat)
                merged = cloneCycleHeadState(cycle);
            if (widenCycleState(*previous, *current, cycle))
            {
                increasing = false;
                // The previous body pass ran with the same widened head.
                // Use its back-edge merge for the first narrowing step.
                if (skipRepeat)
                {
                    previous = cloneCycleHeadState(cycle);
                    if (narrowCycleState(*previous, *merged, cycle))
                    {
                        // Exits read the merged head on a stable narrowing.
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
            if (stable)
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

        if (pre::inPhase())
        {
            const PreList& list = preList(cycle);
            const ComponentContext base = callContext();
            const ActTask actTask = actTaskCapture();
            pre::run(list.dag, [&](std::uint32_t index)
            {
                ActTaskScope task(actTask);
                ContextScope scope(base);
                KeyScope keys(list.keyReads[index], list.keyAdds[index]);
                handleWTOComponent(list.comps[index], caller);
            });
        }
        else
            for (const ICFGWTOComp* comp : cycle->getWTOComponents())
                handleWTOComponent(comp, caller);
    }
}
