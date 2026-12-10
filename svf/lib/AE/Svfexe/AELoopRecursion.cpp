#include <string>
#include <vector>
#include <cstdio>
#include <algorithm>
#include <map>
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
#include <set>
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/PAG.h"
#include "Util/Options.h"
#include "WPA/Andersen.h"
#include <cstdlib>
#include <iostream>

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

    const bool fixpoint =
        equivalentValues(next, previousDense);
    abstractTrace_.insert_or_assign(head, std::move(next));
    return fixpoint;
}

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
    u64_t checked = 0, above = 0, replay = 0, below = 0;
    u64_t guardedChecked = 0, guardedAbove = 0, guardedReplay = 0, guardedBelow = 0, printed = 0;
    // Cases the comparison on the stored address maps classed differently
    // (above, replay or below there, not here): paged/small layout artifacts.
    u64_t artifactAbove = 0, artifactReplay = 0, artifactBelow = 0;
    u64_t guardedArtifactAbove = 0, guardedArtifactReplay = 0, guardedArtifactBelow = 0;
    u64_t candidates = 0, skipped = 0, refusedGeneration = 0, refusedGep = 0, refusedGrowth = 0,
          refusedEntries = 0, refusedInner = 0, refusedNoStamp = 0;
    bool repeatOn = false;
    ~LoopSkipStats()
    {
        // Static destruction order across files is unspecified, so no option read here.
        if (checked)
            std::cerr << "AE_LOOP_SKIP_CHECK checked=" << checked << " above=" << above << " replay=" << replay
                      << " below=" << below << " guarded_checked=" << guardedChecked
                      << " guarded_above=" << guardedAbove << " guarded_replay=" << guardedReplay
                      << " guarded_below=" << guardedBelow << " artifact_above=" << artifactAbove
                      << " artifact_replay=" << artifactReplay << " artifact_below=" << artifactBelow
                      << " guarded_artifact_above=" << guardedArtifactAbove
                      << " guarded_artifact_replay=" << guardedArtifactReplay
                      << " guarded_artifact_below=" << guardedArtifactBelow << "\n";
        if (candidates)
            std::cerr << "AE_LOOP_SKIP_GUARD candidates=" << candidates << " skipped=" << skipped
                      << " refused_generation=" << refusedGeneration << " refused_gep=" << refusedGep
                      << " refused_growth=" << refusedGrowth << " refused_entries=" << refusedEntries
                      << " refused_inner=" << refusedInner << " refused_no_stamp=" << refusedNoStamp
                      << " repeat=" << repeatOn << "\n";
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
    stamp.entries = entryChanges_.load(std::memory_order_relaxed);
    return stamp;
}

// HEAD_COUNTS (diagnostic, Room #4570): per WTO cycle head, how often the cycle is entered, how many
// iterations, widenings and narrowings it runs; printed at exit when HEAD_COUNTS is set. Same format as our
// engine's AE_HEAD_COUNTS so the two tables line up by function and source line.
namespace
{
struct HeadCountRow
{
    std::string fun, loc;
    unsigned long long entries = 0, iterations = 0, maxIterations = 0, widen = 0, narrow = 0;
};
struct HeadCounts
{
    std::map<SVF::NodeID, HeadCountRow> rows;
    ~HeadCounts()
    {
        if (rows.empty())
            return;
        std::vector<std::pair<SVF::NodeID, HeadCountRow>> v(rows.begin(), rows.end());
        std::sort(v.begin(), v.end(), [](const auto& a, const auto& b) { return a.second.iterations > b.second.iterations; });
        unsigned long long total = 0;
        for (const auto& r : v)
            total += r.second.iterations;
        std::fprintf(stderr, "HEAD_COUNTS heads=%zu iterations=%llu\n", v.size(), total);
        for (const auto& [id, r] : v)
            std::fprintf(stderr, "HEAD_COUNTS head %u fun=%s entries=%llu iterations=%llu max=%llu widen=%llu narrow=%llu loc=%s\n",
                         id, r.fun.c_str(), r.entries, r.iterations, r.maxIterations, r.widen, r.narrow, r.loc.c_str());
    }
};
HeadCountRow* headCountRow(const SVF::ICFGNode* head)
{
    static const bool on = std::getenv("HEAD_COUNTS") != nullptr;
    if (!on)
        return nullptr;
    static HeadCounts counts;
    HeadCountRow& r = counts.rows[head->getId()];
    if (r.fun.empty())
    {
        r.fun = head->getFun() ? head->getFun()->getName() : "?";
        r.loc = head->getSourceLoc();
    }
    return &r;
}
} // namespace

void AbstractInterpretation::handleLoopOrRecursion(const ICFGCycleWTO* cycle, const CallICFGNode* caller)
{
    const ICFGNode* cycle_head = cycle->head()->getICFGNode();
    HeadCountRow* headRow = headCountRow(cycle_head);
    if (headRow)
        ++headRow->entries;
    unsigned long long headIterations = 0;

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
    for (u32_t iteration = 0;; ++iteration)
    {
        if (headRow)
        {
            ++headRow->iterations;
            if (++headIterations > headRow->maxIterations)
                headRow->maxIterations = headIterations;
        }
        if (passStart)
        {
            passEnd = loopPassStamp();
            nestedSame = true;
            const auto now = nestedStates();
            for (std::size_t i = 0; i < now.size() && nestedSame; ++i)
                nestedSame = now[i].has_value() == nestedStart[i].has_value() &&
                             (!now[i] || now[i]->isIdenticalTo(*nestedStart[i]));
        }
        if (mergeStatesFromPredecessors(cycle_head))
            handleICFGNode(cycle_head);

        // AE_READ_CHECK: the iteration's snapshots and comparisons read for
        // the head (ReadCheck.h); the body's transfers below read for their nodes.
        std::optional<readcheck::HeadScope> atHead(std::in_place, cycle_head);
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
            if ((headRow && ++headRow->widen, widenCycleState(*previous, *current, cycle)))
            {
                increasing = false;
                // The previous body pass ran with the same widened head.
                // Use its back-edge merge for the first narrowing step, if
                // that pass read no state it could itself have grown.
                bool guarded = false;
                if (skipRepeat || skipCheck)
                {
                    ++loopSkipStats.candidates;
                    loopSkipStats.repeatOn |= skipRepeat;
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
                    if ((headRow && ++headRow->narrow, narrowCycleState(*previous, *merged, cycle)))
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
            const bool stable = (headRow && (widenOnReplay ? ++headRow->widen : ++headRow->narrow), widenOnReplay) ? widenCycleState(*previous, *current, cycle)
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

        if (skipRepeat || skipCheck)
        {
            passStart = loopPassStamp();
            nestedStart = nestedStates();
        }
        passEnd.reset();
        for (const ICFGWTOComp* comp : cycle->getWTOComponents())
            handleWTOComponent(comp, caller);
    }
}
