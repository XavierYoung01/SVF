//===- SparseAbstractInterpretation.cpp -- Sparse Abstract Execution----//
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
//===---------------------------------------------------------------------===//

#include "AE/Svfexe/SparseAbstractInterpretation.h"
#include "AE/Svfexe/NodeScalarReads.h"
#include "AE/Svfexe/RelationalOptions.h"

#include "Graphs/SVFG.h"
#include "Graphs/SparseObjGraph.h"
#include "MSSA/SVFGBuilder.h"
#include "Graphs/PAG.h"
#include "Util/Options.h"

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <optional>
#include <set>
#include <utility>
#include <atomic>
#include <cstdio>
#include <map>
#include <mutex>
#include <string>

namespace SVF
{

// AE_READ_CHECK (diagnostic, Room #3045/#3049): each scalar a node's transfer
// reads must be defined at the node or be on the node's NodeScalarReads list,
// the list the memo key and preNodeSets are built from; a site actual counts
// only for the site the entry joins. Reads made while merging predecessors,
// probing or installing a memo input are not checked (the key holds the
// merged head state). Prints AE_READ_MISS once per (node, variable) and
// AE_READ_CHECK totals at exit. One thread.
namespace readcheck
{
static bool on()
{
    static const bool enabled = std::getenv("AE_READ_CHECK") != nullptr;
    return enabled;
}
static thread_local int muted = 0;
struct Mute
{
    Mute() { ++muted; }
    ~Mute() { --muted; }
};
static std::mutex mutex;
static std::set<std::pair<NodeID, NodeID>> seen;
static std::map<std::string, std::size_t> kinds;
static std::atomic<std::uint64_t> reads{0}, misses{0};
static const char* statementName(const SVFStmt* statement)
{
    static const char* const names[] = {"addr", "copy", "store", "load", "callpe", "retpe", "gep", "phi",
                                        "select", "cmp", "binary", "unary", "branch", "fork", "join"};
    const auto kind = static_cast<std::size_t>(statement->getEdgeKind());
    return kind < sizeof(names) / sizeof(names[0]) ? names[kind] : "other";
}
static std::string nodeShape(const ICFGNode* node)
{
    std::string shape = SVFUtil::isa<CallICFGNode>(node) ? "call" : SVFUtil::isa<RetICFGNode>(node) ? "ret"
                        : SVFUtil::isa<FunEntryICFGNode>(node) ? "entry" : SVFUtil::isa<FunExitICFGNode>(node) ? "exit"
                        : SVFUtil::isa<GlobalICFGNode>(node) ? "global" : "intra";
    for (const SVFStmt* statement : node->getSVFStmts())
        shape += std::string("+") + statementName(statement);
    return shape;
}
struct Report
{
    ~Report()
    {
        if (!on())
            return;
        std::fprintf(stderr, "AE_READ_CHECK reads=%llu misses=%llu distinct=%zu\n",
                     static_cast<unsigned long long>(reads.load()), static_cast<unsigned long long>(misses.load()),
                     seen.size());
        for (const auto& [kind, count] : kinds)
            std::fprintf(stderr, "AE_READ_CHECK_KIND %s distinct=%zu\n", kind.c_str(), count);
    }
};
static Report report;
} // namespace readcheck

void SemiSparseAbstractInterpretation::readCheck(const ValVar* var, const ICFGNode* reader) const
{
    if (!readcheck::on() || readcheck::muted > 0 || !var)
        return;
    const ICFGNode* node = transferNode();
    if (!node)
        return;
    readcheck::reads.fetch_add(1, std::memory_order_relaxed);
    if (var->getICFGNode() == node || getICFGNode(var) == node || !adapter_.contains(*var))
        return;
    auto* self = const_cast<SemiSparseAbstractInterpretation*>(this);
    bool listed = false;
    forEachScalarRead(*icfg, node, &AbstractInterpretation::nullComparisonOperand,
                      [&](const SVFVar* read, ScalarRead kind, const ICFGNode* site)
    {
        if (listed || read != var)
            return;
        if (kind == ScalarRead::SiteActual && !self->entryJoins(node, site))
            return;
        if (kind == ScalarRead::AllocationSize && !allocationSizeStateEnabled())
            return;
        listed = true;
    });
    if (listed)
        return;
    readcheck::misses.fetch_add(1, std::memory_order_relaxed);
    const SVFStmt* definition = var->getInEdges().empty() ? nullptr : *var->getInEdges().begin();
    const std::string shape = readcheck::nodeShape(node);
    const std::string kind = shape + " <- " + (definition ? readcheck::statementName(definition) : "none") +
                             (reader == node ? "" : " (reader elsewhere)");
    std::lock_guard<std::mutex> lock(readcheck::mutex);
    if (!readcheck::seen.emplace(node->getId(), var->getId()).second)
        return;
    ++readcheck::kinds[kind];
    const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
    const FunObjVar* callee = call ? call->getCalledFunction() : nullptr;
    std::fprintf(stderr, "AE_READ_MISS node=%u fun=%s shape=%s callee=%s var=%u def_node=%u def=%s reader=%u\n",
                 node->getId(), node->getFun() ? node->getFun()->getName().c_str() : "-", shape.c_str(),
                 callee ? callee->getName().c_str() : "-", var->getId(), getICFGNode(var)->getId(),
                 definition ? readcheck::statementName(definition) : "none", reader ? reader->getId() : 0);
}

static const Option<bool> SparseRoutesOption(
    "ae-sparse-routes",
    "Let a memory route pass a conditional branch that cannot refine its object; "
    "a definition that passed one counts at its target only through a live arm",
    false);
static const Option<bool> PreserveFeasibleBranchMemory(
    "ae-preserve-feasible-branch-memory",
    "Keep unrefined memory when flow enters an arm whose memory refinement fails",
    true);

SemiSparseAbstractInterpretation::SemiSparseAbstractInterpretation()
{
    preAnalysis->initCycleValVars();
    for (const SVFStmt* statement : svfir->getSVFStmtSet(SVFStmt::Cmp))
    {
        const auto& cmp = *SVFUtil::cast<CmpStmt>(statement);
        const ValVar* operand = nullComparisonOperand(cmp);
        if (!operand || cmp.getRes()->getInEdges().size() != 1)
            continue;
        const auto* definition = getICFGNode(operand)->getBB();
        for (const SVFStmt* use : cmp.getRes()->getOutEdges())
        {
            const auto* branch = SVFUtil::dyn_cast<BranchStmt>(use);
            if (!branch || branch->getNumSuccessors() != 2 ||
                    branch->getSuccessorCondValue(0) != 1 ||
                    branch->getSuccessorCondValue(1) != 0)
                continue;
            const auto* source = branch->getICFGNode();
            const auto* function = source->getFun();
            if (!function || operand->getFunction() != function)
                continue;
            for (const auto& [successor, value] : branch->getSuccessors())
            {
                const auto* block = successor->getBB();
                // A single incoming ICFG edge makes block dominance imply
                // edge dominance. Ignore guards whose region can redefine p.
                if (!block || block == source->getBB() ||
                        successor->getInEdges().size() != 1 ||
                        (*successor->getInEdges().begin())->getSrcNode() != source ||
                        (definition && function->dominate(block, definition)))
                    continue;
                nullGuards_[operand].emplace_back(
                    block, (cmp.getPredicate() == CmpStmt::ICMP_EQ) == (value == 1));
            }
        }
    }
}

const ICFGNode* SemiSparseAbstractInterpretation::getICFGNode(const ValVar* var) const
{
    if (!var->getICFGNode())
        return icfg->getGlobalICFGNode();
    if (SVFUtil::isa<CallICFGNode>(var->getICFGNode()) && SVFUtil::isa<RetValPN>(var))
        return SVFUtil::cast<CallICFGNode>(var->getICFGNode())->getRetICFGNode();
    return var->getICFGNode();
}

SVF::Interval SemiSparseAbstractInterpretation::getInterval(const ValVar* var, const ICFGNode* reader)
{
    preCensusValue(var, reader, getICFGNode(var));
    readCheck(var, reader);
    return Base::getInterval(var, getICFGNode(var));
}

SVF::Interval SemiSparseAbstractInterpretation::getDefinedInterval(const ValVar* var, const ICFGNode* reader)
{
    preCensusValue(var, reader, getICFGNode(var));
    readCheck(var, reader);
    return Base::getDefinedInterval(var, getICFGNode(var));
}

SVF::AddressSet SemiSparseAbstractInterpretation::getAddressSet(const ValVar* var,
        const ICFGNode* use)
{
    preCensusValue(var, use, getICFGNode(var));
    readCheck(var, use);
    AddressSet value = Base::getAddressSet(var, getICFGNode(var));
    if (!var->isPointer() || !use->getBB() || value.isBottom() ||
            use->getFun() != var->getFunction())
        return value;
    const auto guards = nullGuards_.find(var);
    if (guards != nullGuards_.end())
        for (const auto& [block, equal] : guards->second)
            if (use->getFun()->dominate(block, use->getBB()))
                value = refineNullComparison(std::move(value), equal);
    return value;
}

bool SemiSparseAbstractInterpretation::hasAbsValue(const ValVar* var, const ICFGNode* reader) const
{
    preCensusValue(var, reader, getICFGNode(var));
    readCheck(var, reader);
    return Base::hasAbsValue(var, getICFGNode(var));
}

bool SemiSparseAbstractInterpretation::numericalValueMayBeUninitialized(const ValVar* var, const ICFGNode* reader) const
{
    preCensusValue(var, reader, getICFGNode(var));
    readCheck(var, reader);
    return Base::numericalValueMayBeUninitialized(var, getICFGNode(var));
}

void SemiSparseAbstractInterpretation::updateValue(const ValVar* var,
        const SVF::Interval& interval, const SVF::AddressSet& addresses, const ICFGNode* node)
{
    preCensusWrite(var, var->getICFGNode() ? var->getICFGNode() : node);
    Base::updateValue(var, interval, addresses, var->getICFGNode() ? var->getICFGNode() : node);
}

void SemiSparseAbstractInterpretation::addUninitializedNumericalAlternative(const ValVar* var, const ICFGNode* node)
{
    Base::addUninitializedNumericalAlternative(var, var->getICFGNode() ? var->getICFGNode() : node);
}

std::set<SVF::Variable> SemiSparseAbstractInterpretation::scalarVariables(
    const State& state) const
{
    std::set<SVF::Variable> scalars;
    const auto addScalars = [&](const std::vector<SVF::Variable>& variables)
    {
        for (SVF::Variable variable : variables)
            if (adapter_.isScalar(variable))
                scalars.insert(variable);
    };
    addScalars(state.initializedVariables());
    addScalars(state.numerical().supportVariables());
    addScalars(state.addresses().nonDefaultVariables());
    return scalars;
}

void SemiSparseAbstractInterpretation::forgetScalarValues(State& state) const
{
    for (SVF::Variable variable : scalarVariables(state))
        state.resetValue(variable);
}

SemiSparseAbstractInterpretation::State
SemiSparseAbstractInterpretation::propagatedState(const State& source) const
{
    State result = source;
    forgetScalarValues(result);
    return result;
}

void SemiSparseAbstractInterpretation::updateFlowState(const ICFGNode* node, State incoming)
{
    // SSA values remain at their definition sites when memory is replaced.
    const auto old = std::as_const(abstractTrace_).find(node);
    if (old != abstractTrace_.end())
    {
        std::vector<NodeID> carried;
        for (SVF::Variable var : scalarVariables(old->second))
        {
            incoming.assignValueFrom(var, old->second, var);
            if (preCensusOn())
                carried.push_back(var.id());
        }
        preCensusCarry(node, carried);
    }
    abstractTrace_.insert_or_assign(node, std::move(incoming));
}

void SemiSparseAbstractInterpretation::copyAbstractState(const ICFGNode* source, const ICFGNode* destination)
{
    State incoming = state(source);
    forgetScalarValues(incoming);
    updateFlowState(destination, std::move(incoming));
}

void SemiSparseAbstractInterpretation::preNodeSets(const ICFGNode* node, NodeBS& reads,
                                                   NodeBS& writes)
{
    Base::preNodeSets(node, reads, writes);
    // A value lives at its definition node; updateValue writes at the raw
    // definition node and reads use getICFGNode, so both are named.
    const auto add = [&](const SVFVar* operand, bool write)
    {
        const auto* var = operand ? SVFUtil::dyn_cast<ValVar>(operand) : nullptr;
        if (!var)
            return;
        const ICFGNode* mapped = getICFGNode(var);
        const ICFGNode* raw = var->getICFGNode() ? var->getICFGNode() : node;
        reads.set(mapped->getId());
        reads.set(raw->getId());
        if (write)
            writes.set(raw->getId());
    };
    // Reads: the list the memo key is built from (NodeScalarReads.h).
    forEachScalarRead(*icfg, node, &AbstractInterpretation::nullComparisonOperand,
                      [&](const SVFVar* operand, ScalarRead kind, const ICFGNode*)
    {
        if (kind == ScalarRead::SiteActual && preEntryCallerSets_)
            return; // the activating site's actuals: preEntrySiteReads
        add(operand, false);
    });
    for (const SVFStmt* statement : node->getSVFStmts())
        add(statement->getDstNode(), !SVFUtil::isa<StoreStmt>(statement));
    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
    {
        if (call->getRetICFGNode()->getActualRet())
            add(call->getRetICFGNode()->getActualRet(), true);
    }
    else if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
    {
        if (ret->getActualRet())
            add(ret->getActualRet(), true);
    }
    else if (const auto* entry = SVFUtil::dyn_cast<FunEntryICFGNode>(node))
    {
        for (const SVFVar* parameter : entry->getFormalParms())
            add(parameter, true);
    }
}

void SemiSparseAbstractInterpretation::preEntrySiteReads(const ICFGNode* entry, const ICFGNode* site,
                                                         NodeBS& reads)
{
    Base::preEntrySiteReads(entry, site, reads);
    for (const SVFStmt* statement : entry->getSVFStmts())
        if (const auto* callPE = SVFUtil::dyn_cast<CallPE>(statement))
            for (u32_t index = 0; index < callPE->getOpVarNum(); ++index)
            {
                if (callPE->getOpCallICFGNode(index) != site)
                    continue;
                const auto* var = SVFUtil::dyn_cast<ValVar>(callPE->getOpVar(index));
                if (!var)
                    continue;
                reads.set(getICFGNode(var)->getId());
                reads.set((var->getICFGNode() ? var->getICFGNode() : entry)->getId());
            }
}

SemiSparseAbstractInterpretation::BranchMemory SemiSparseAbstractInterpretation::refineBranchMemory(
    const IntraCFGEdge* branch, const State& input, std::optional<State>& refined)
{
    // Feasibility belongs to the control edge, even when a memory route
    // carries values from a different snapshot.
    if (!isBranchEdgeFeasibleAt(branch, branch->getSrcNode()))
        return BranchMemory::Infeasible;
    refined.emplace(input);
    return collectBranchRefinement(branch, *refined) ? BranchMemory::Refined : BranchMemory::Unrefined;
}

bool SemiSparseAbstractInterpretation::mergeStatesFromPredecessors(const ICFGNode* node)
{
    readcheck::Mute mute;
    OvlAt ovlAt(node);
    CensusAt censusAt(node);
    State merged = bottomState();
    bool hasFeasiblePredecessor = false;
    for (const ICFGEdge* edge : node->getInEdges())
    {
        const ICFGNode* predecessor = edge->getSrcNode();
        // C: other call sites are not read at all (overlays keep them elsewhere).
        if (SVFUtil::isa<CallCFGEdge>(edge) && !entryJoins(node, predecessor)) continue;
        if (!hasAbsState(predecessor)) continue;
        const auto* branch = SVFUtil::dyn_cast<IntraCFGEdge>(edge);
        if (!branch && !SVFUtil::isa<CallCFGEdge>(edge) && !SVFUtil::isa<RetCFGEdge>(edge)) continue;
        if (SVFUtil::isa<RetCFGEdge>(edge))
            preCensusRead(node, SVFUtil::cast<RetICFGNode>(node)->getCallICFGNode(), CensusRead::Flow);
        if (SVFUtil::isa<RetCFGEdge>(edge) && Options::HandleRecur() != TOP &&
                !hasAbsState(SVFUtil::cast<RetICFGNode>(node)->getCallICFGNode())) continue;
        preCensusRead(node, predecessor, CensusRead::Flow);
        if (branch && branch->getCondition())
        {
            const State& input = state(predecessor);
            std::optional<State> refined;
            const BranchMemory decision = refineBranchMemory(branch, input, refined);
            if (decision == BranchMemory::Infeasible) continue;
            merged.joinWith(propagatedState(decision == BranchMemory::Unrefined &&
                                            PreserveFeasibleBranchMemory() ? input : *refined));
        }
        else
            merged.joinWith(propagatedState(state(predecessor)));
        hasFeasiblePredecessor = true;
    }
    if (hasFeasiblePredecessor)
        updateFlowState(node, std::move(merged));
    return hasFeasiblePredecessor;
}

static const Option<bool> ComponentMemoTransferOperands(
    "ae-component-memo-transfer-operands",
    "Include store destinations and actual call arguments in the component memo key",
    true);

void SemiSparseAbstractInterpretation::collectComponentScalarInputs(
    const ICFGNode* node, State& input)
{
    readcheck::Mute mute;
    OvlAt ovlAt(node);
    const auto copyValue = [&](const SVFVar* operand)
    {
        const auto* var = SVFUtil::dyn_cast<ValVar>(operand);
        if (var && adapter_.contains(*var) && getICFGNode(var) != node &&
                hasAbsValue(var, node))
        {
            const Variable key = adapter_.variable(*var);
            input.assignValueFrom(key, state(getICFGNode(var)), key);
        }
    };
    // The key holds every scalar the node's transfer reads (NodeScalarReads.h,
    // the list preNodeSets also uses), filtered by kind.
    const bool includeTransferOperands = ComponentMemoTransferOperands();
    forEachScalarRead(*icfg, node, &AbstractInterpretation::nullComparisonOperand,
                      [&](const SVFVar* operand, ScalarRead kind, const ICFGNode* site)
    {
        switch (kind)
        {
        case ScalarRead::SiteActual:
            // C: the entry's key holds the actuals its transfer reads.
            if (entryJoins(node, site))
            {
                CensusVia via(site);
                copyValue(operand);
            }
            return;
        case ScalarRead::CalleeOutput:
            if (cKeySkipsCalleeOutput(node))
                return; // C: produced by the component's own call
            break;
        case ScalarRead::StoreTarget:
        case ScalarRead::CallArgument:
            if (!includeTransferOperands)
                return;
            break;
        case ScalarRead::AllocationSize:
            if (!allocationSizeStateEnabled())
                return;
            break;
        default:
            break;
        }
        copyValue(operand);
    });
}

std::unique_ptr<SVF::AbstractDomain>
SemiSparseAbstractInterpretation::cloneCycleHeadState(const ICFGCycleWTO* cycle)
{
    CensusAt censusAt(cycle->head()->getICFGNode());
    State snapshot = state(cycle->head()->getICFGNode());
    forgetScalarValues(snapshot);
    for (const ValVar* var : preAnalysis->getCycleValVars(cycle))
    {
        const ICFGNode* defSite = var->getICFGNode();
        if (!defSite || !adapter_.contains(*var))
            continue;
        if (RelationalOptions::WidenLoopValues())
        {
            defSite = getICFGNode(var);
            if (hasAbsState(defSite))
            {
                const auto variable = adapter_.variable(*var);
                snapshot.assignValueFrom(variable, state(defSite), variable);
            }
        }
        else if (hasAbsValue(var, defSite))
            assignValue(snapshot, adapter_.variable(*var), getInterval(var, defSite), getAddressSet(var, defSite));
    }
    return std::make_unique<State>(std::move(snapshot));
}

void SemiSparseAbstractInterpretation::scatterCycleValues(const State& snapshot, const ICFGNode* node)
{
    if (RelationalOptions::WidenLoopValues())
    {
        for (Variable variable : scalarVariables(snapshot))
            if (const ValVar* var = adapter_.value(variable))
            {
                const auto* defSite = getICFGNode(var);
                if (!hasAbsState(defSite))
                    continue;
                ensureState(defSite).assignValueFrom(variable, snapshot, variable);
            }
        return;
    }
    for (SVF::Variable variable : snapshot.initializedVariables())
        if (const ValVar* var = adapter_.value(variable))
        {
            const SVF::Interval interval = snapshot.interval(variable);
            const SVF::AddressSet addresses = snapshot.addressSet(variable);
            const ICFGNode* target = var->getICFGNode() ? var->getICFGNode() : node;
            // Pre-scheduled runtime: a value defined outside the cycle is not
            // in the cycle's write set and other tasks may read or write it.
            // Write it only when the write changes it (counted; Room #1714).
            if ((pre::inPhase() || preCountScatter()) && !preInCycle(node, target))
            {
                const bool unchanged = preValueUnchanged(var, interval, addresses, target);
                preNoteOutsideWrite(!unchanged);
                if (unchanged && pre::inPhase())
                    continue;
            }
            updateValue(var, interval, addresses, node);
        }
}

bool SemiSparseAbstractInterpretation::widenCycleState(const SVF::AbstractDomain& previous,
        const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const bool fixpoint = Base::widenCycleState(previous, current, cycle);
    const ICFGNode* head = cycle->head()->getICFGNode();
    const State snapshot = state(head);
    scatterCycleValues(snapshot, head);
    return fixpoint;
}

bool SemiSparseAbstractInterpretation::narrowCycleState(const SVF::AbstractDomain& previous,
        const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const bool fixpoint = Base::narrowCycleState(previous, current, cycle);
    if (!fixpoint)
    {
        const ICFGNode* head = cycle->head()->getICFGNode();
        const State snapshot = state(head);
        scatterCycleValues(snapshot, head);
    }
    return fixpoint;
}

namespace
{
void collectCycleNodes(const ICFGCycleWTO* cycle, Set<const ICFGNode*>& nodes)
{
    nodes.insert(cycle->head()->getICFGNode());
    for (const ICFGWTOComp* component : cycle->getWTOComponents())
        if (const auto* singleton = SVFUtil::dyn_cast<ICFGSingletonWTO>(component))
            nodes.insert(singleton->getICFGNode());
        else
            collectCycleNodes(SVFUtil::cast<ICFGCycleWTO>(component), nodes);
}

/// Nodes with an intra-procedural edge out of a WTO cycle they belong to.
void collectLoopExits(const ICFGWTOComp* component, Set<const ICFGNode*>& exits)
{
    const auto* cycle = SVFUtil::dyn_cast<ICFGCycleWTO>(component);
    if (!cycle)
        return;
    Set<const ICFGNode*> nodes;
    collectCycleNodes(cycle, nodes);
    for (const ICFGNode* node : nodes)
        for (const ICFGEdge* edge : node->getOutEdges())
            if (SVFUtil::isa<IntraCFGEdge>(edge) && !nodes.count(edge->getDstNode()))
                exits.insert(node);
    for (const ICFGWTOComp* inner : cycle->getWTOComponents())
        collectLoopExits(inner, exits);
}
} // namespace

FullSparseAbstractInterpretation::FullSparseAbstractInterpretation()
{
    SVFGBuilder builder(true);
    builder.buildFullSVFG(preAnalysis->getPointerAnalysis());
    Set<const ICFGNode*> loopExits;
    if (SparseRoutesOption())
        for (const auto& [fun, wto] : preAnalysis->getFuncToWTO())
        {
            (void)fun;
            for (const ICFGWTOComp* component : wto->getWTOComponents())
                collectLoopExits(component, loopExits);
        }
    objRoutes_ = std::make_unique<SparseObjGraph>(
                     *builder.getSVFG(), *icfg, *preAnalysis->getPointerAnalysis(),
                     *svfir, SparseRoutesOption(), std::move(loopExits));
    // AE_ROUTE_SHAPE (diagnostic): route edges by where they cross functions.
    // body_from_other counts routes from another function's node straight
    // into a body node (neither entry nor return site), the C1 body class.
    if (std::getenv("AE_ROUTE_SHAPE"))
    {
        std::uint64_t self = 0, intra = 0, global = 0, entryFromCall = 0, entryOther = 0,
                      retFromCallee = 0, retOther = 0, bodyOther = 0;
        unsigned shown = 0;
        for (const auto& [id, node] : *icfg)
        {
            (void)id;
            for (const auto* edge : objRoutes_->getInputs(node))
            {
                const ICFGNode* source = edge->getSrcNode()->getICFGNode();
                if (source == node)
                    ++self;
                else if (!source->getFun())
                    ++global;
                else if (source->getFun() == node->getFun())
                    ++intra;
                else if (SVFUtil::isa<FunEntryICFGNode>(node))
                    ++(SVFUtil::isa<CallICFGNode>(source) ? entryFromCall : entryOther);
                else if (SVFUtil::isa<RetICFGNode>(node))
                    ++(SVFUtil::isa<FunExitICFGNode>(source) ? retFromCallee : retOther);
                else
                {
                    ++bodyOther;
                    if (shown++ < 8)
                        SVFUtil::errs() << "AE_ROUTE_SHAPE body_from_other node=" << node->getId()
                                        << " fun=" << node->getFun()->getName() << " source=" << source->getId()
                                        << " source_fun=" << source->getFun()->getName() << '\n';
                }
            }
        }
        SVFUtil::errs() << "AE_ROUTE_SHAPE self=" << self << " intra=" << intra << " global=" << global
                        << " entry_from_call=" << entryFromCall << " entry_other=" << entryOther
                        << " ret_from_exit=" << retFromCallee << " ret_other=" << retOther
                        << " body_from_other=" << bodyOther << '\n';
    }
}

bool FullSparseAbstractInterpretation::isArmLive(const IntraCFGEdge* passed)
{
    // The test the merge applies to a route leaving this branch on this edge.
    const ICFGNode* branch = passed->getSrcNode();
    if (!hasAbsState(branch))
        return false;
    if (!passed->getCondition())
        return !state(branch).isBottom();
    if (!isBranchEdgeFeasibleAt(passed, branch))
        return false;
    State refined = state(branch);
    return collectBranchRefinement(passed, refined);
}

FullSparseAbstractInterpretation::~FullSparseAbstractInterpretation() = default;

FullSparseAbstractInterpretation::State FullSparseAbstractInterpretation::
propagatedState(const State& source) const
{
    if (source.isBottom())
        return bottomState();
    State result = topState();
    result.lifetimes() = source.lifetimes();
    result.copyAllocationSizesFrom(source);
    result.copyWalkMarkersFrom(source);
    return result;
}

void FullSparseAbstractInterpretation::storeValue(const ValVar* pointer,
        const Interval& interval,
        const AddressSet& addresses,
        const ICFGNode* node, const SVFType* accessType, u64_t alignment)
{
    const AddressSet targets = Base::getAddressSet(pointer, node);
    Base::storeValue(pointer, interval, addresses, node, accessType, alignment);
    auto record = [&](Location location)
    {
        if (const ObjVar* object = objectAt(location))
            recordMemoryDefinition(*object, node);
    };
    if (targets.hasUnknownObject())
    {
        preCheckAll();
        for (const auto& [location, variable] : adapter_.memoryLayout().cells())
        {
            (void)variable;
            record(location);
        }
    }
    else
        for (Location location : targets)
            record(location);
}

void FullSparseAbstractInterpretation::recordMemoryDefinition(
    const ObjVar& object, const ICFGNode* node)
{
    if (memoryVariable(object, state(node)) == adapter_.contentVariable(object))
        memoryDefinitionSupport_[node].set(object.getId());
}

std::optional<FullSparseAbstractInterpretation::ComponentInput>
FullSparseAbstractInterpretation::probeComponentInput(const ICFGNode* node, bool exact)
{
    readcheck::Mute mute;
    const auto oldSupport = std::as_const(memoryDefinitionSupport_).find(node);
    std::optional<NodeBS> support;
    if (oldSupport != memoryDefinitionSupport_.end())
        support = oldSupport->second;
    auto input = Base::probeComponentInput(node, exact);
    const auto current = memoryDefinitionSupport_.find(node);
    if (input && current != memoryDefinitionSupport_.end())
        input->memorySupport = std::move(current->second);
    if (support)
        memoryDefinitionSupport_.insert_or_assign(node, std::move(*support));
    else
        memoryDefinitionSupport_.erase(node);
    return input;
}

void FullSparseAbstractInterpretation::installComponentInput(const ICFGNode* node,
                                                            ComponentInput input)
{
    readcheck::Mute mute;
    if (input.memorySupport.empty())
        memoryDefinitionSupport_.erase(node);
    else
        memoryDefinitionSupport_.insert_or_assign(node, std::move(input.memorySupport));
    Base::installComponentInput(node, std::move(input));
}

void FullSparseAbstractInterpretation::preNodeSets(const ICFGNode* node, NodeBS& reads,
                                                   NodeBS& writes)
{
    Base::preNodeSets(node, reads, writes);
    // Memory reaches the node along its routes; J1 reads each passed branch.
    const bool callerOnly = preEntryCallerSets_ && SVFUtil::isa<FunEntryICFGNode>(node);
    for (const auto* edge : objRoutes_->getInputs(node))
    {
        const ICFGNode* source = edge->getSrcNode()->getICFGNode();
        if (callerOnly && source != node && SVFUtil::isa<CallICFGNode>(source))
            continue; // the activating site's routes: preEntrySiteReads
        reads.set(source->getId());
        if (const auto* arrivals = objRoutes_->getArrivals(edge))
            for (const auto& [passed, bases] : arrivals->passed)
            {
                (void)bases;
                reads.set(passed->getSrcNode()->getId());
            }
    }
}

void FullSparseAbstractInterpretation::preEntrySiteReads(const ICFGNode* entry, const ICFGNode* site,
                                                         NodeBS& reads)
{
    Base::preEntrySiteReads(entry, site, reads);
    for (const auto* edge : objRoutes_->getInputs(entry))
    {
        if (edge->getSrcNode()->getICFGNode() != site)
            continue;
        if (const auto* arrivals = objRoutes_->getArrivals(edge))
            for (const auto& [passed, bases] : arrivals->passed)
            {
                (void)bases;
                reads.set(passed->getSrcNode()->getId());
            }
    }
}

void FullSparseAbstractInterpretation::collectComponentRouteInputs(const ICFGNode* node,
        const Set<const ICFGNode*>& inside, ComponentRoutes& inputs)
{
    readcheck::Mute mute;
    OvlAt ovlAt(node);
    for (const auto* edge : objRoutes_->getInputs(node))
    {
        const auto* source = edge->getSrcNode()->getICFGNode();
        // C: a callee output at a return site whose call is in the component
        // comes from the component's own run (tested first: under overlays
        // that callee has no record before the component runs).
        if (entryCallerOnly() && source->getFun() != node->getFun())
            if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
                if (inside.count(ret->getCallICFGNode()))
                    continue;
        if (inside.count(source) || inputs.count(source->getId()) || !hasAbsState(source))
            continue;
        auto sourceState = state(source);
        collectComponentScalarInputs(source, sourceState);
        const auto support = std::as_const(memoryDefinitionSupport_).find(source);
        inputs.emplace(source->getId(), ComponentRouteInput{std::move(sourceState),
                       support == memoryDefinitionSupport_.end() ? NodeBS{} : support->second});
    }
}

bool FullSparseAbstractInterpretation::mergeStatesFromPredecessors(
    const ICFGNode* node)
{
    readcheck::Mute mute;
    OvlAt ovlAt(node);
    std::optional<State> previous;
    NodeBS previousSupport;
    const auto& edges = objRoutes_->getInputs(node);
    for (const auto* edge : edges)
        if (edge->getSrcNode()->getICFGNode() == node && hasAbsState(node))
        {
            previous = state(node);
            previousSupport = std::move(memoryDefinitionSupport_[node]);
            break;
        }
    memoryDefinitionSupport_.erase(node);
    if (!Base::mergeStatesFromPredecessors(node))
        return false;
    const double memoryStart = pre::spanClock();
    State& merged = ensureState(node);
    NodeBS pulled;
    static const bool traceWalkRoutes = std::getenv("AE_WALK_VALUES") != nullptr;
    const auto& statements = node->getSVFStmts();
    const bool traceLoad = traceWalkRoutes && std::any_of(statements.begin(), statements.end(),
        [](const SVFStmt* statement) { return SVFUtil::isa<LoadStmt>(statement); });
    std::vector<std::uint32_t> boundIds;
    const bool targetAllLive = merged.lifetimes().isBottom();
    const NodeID blackHole = svfir->getBlackHoleNode();
    Map<const IntraCFGEdge*, bool> armLive;
    CensusAt censusAt(node);
    const bool entry = SVFUtil::isa<FunEntryICFGNode>(node);
    for (const auto* edge : edges)
    {
        const auto* sourceNode = edge->getSrcNode();
        const ICFGNode* source = sourceNode->getICFGNode();
        // C: memory enters a callee only through its activating call site.
        if (entry && source != node && SVFUtil::isa<CallICFGNode>(source) && !entryJoins(node, source))
            continue;
        // Overlays: a return site's routes from another function come from
        // the callee exit its call ran (Room #2095 P2).
        if (ovlOn() && source != node && source->getFun() && source->getFun() != node->getFun() &&
                !SVFUtil::isa<FunEntryICFGNode>(node) &&
                !(SVFUtil::isa<RetICFGNode>(node) && SVFUtil::isa<FunExitICFGNode>(source)))
        {
            SVFUtil::errs() << "AE_OVL: route from another function into node " << node->getId()
                            << " from " << source->getId() << "\n";
            std::abort();
        }
        if (source != node || previous)
            preCensusRead(node, source, CensusRead::Route);
        const State* input =
            source == node ? (previous ? &*previous : nullptr)
            : (hasAbsState(source) ? &state(source) : nullptr);
        if (!input)
            continue;
        std::optional<State> refined;
        const State* values = input;
        if (sourceNode->branch)
        {
            const BranchMemory decision = refineBranchMemory(sourceNode->branch, *input, refined);
            if (decision == BranchMemory::Infeasible ||
                    (decision == BranchMemory::Unrefined && !PreserveFeasibleBranchMemory()))
                continue;
            if (decision == BranchMemory::Refined)
                values = &*refined;
        }
        // J1: a base that reached this node only by passing a branch counts
        // only if one of the branch edges it passed is feasible there.
        NodeBS dropped;
        if (const auto* arrivals = objRoutes_->getArrivals(edge))
        {
            NodeBS live;
            for (const auto& [passed, bases] : arrivals->passed)
            {
                NodeBS pending = bases;
                pending.intersectWithComplement(arrivals->direct);
                if (pending.empty())
                    continue;
                dropped |= pending;
                auto known = armLive.find(passed);
                if (known == armLive.end())
                {
                    preCensusRead(node, passed->getSrcNode(), CensusRead::Arm);
                    known = armLive.emplace(passed, isArmLive(passed)).first;
                }
                if (known->second)
                    live |= pending;
            }
            dropped.intersectWithComplement(live);
        }
        static const char* probeNode = std::getenv("AE_PROBE_MERGE");
        if (probeNode && node->getId() == (NodeID)std::atoi(probeNode))
        {
            std::string bases, drops;
            for (NodeID base : edge->getBases())
                bases += std::to_string(base) + ",";
            for (NodeID base : dropped)
                drops += std::to_string(base) + ",";
            SVFUtil::errs() << "AE_PROBE_MERGE node=" << node->getId() << " source=" << source->getId()
                            << " live=" << hasAbsState(source) << " branch=" << (sourceNode->branch != nullptr)
                            << " arrivals=" << (objRoutes_->getArrivals(edge) != nullptr)
                            << " bases=" << bases << " dropped=" << drops << '\n';
        }
        static const NodeBS noSupport;
        const auto sourceSupport = std::as_const(memoryDefinitionSupport_).find(source);
        const NodeBS& support = source == node ? previousSupport
                                : sourceSupport != memoryDefinitionSupport_.end() ? sourceSupport->second
                                : noSupport;
        // Other merges may read the same source's support (no shared cursor).
        NodeBS::Reader supportReader(support);
        const bool sourceAllLive = values->lifetimes().isBottom();
        bool canImportFresh = merged.canImportFreshBoxFrom(*values);
        const bool reuseGuards = canImportFresh && values == input &&
                                 sourceAllLive && targetAllLive;
        NodeBS pendingBounds;
        std::optional<State> walkSource;
        const auto importFresh = [&](Variable content,
                                     State::CoordinateInitialization guards, bool batch)
        {
            if (merged.importFreshBoxCoordinate(content, *values, guards, batch) && batch)
                pendingBounds.set(content.id());
        };
        for (NodeID base : edge->getBases())
        {
            if (dropped.test(base))
                continue;
            // No field-set key (E1): a field created by a concurrent task has
            // no value and no definition at the source, which the DAG orders
            // before this merge, so the loop below skips it. Batched and
            // single imports copy the same bounds.
            const auto& fields = svfir->getAllFieldsObjVars(svfir->getBaseObject(base));
            if (traceLoad)
                SVFUtil::errs() << "AE_WALK_ROUTE read=" << node->getId()
                                << " source=" << source->getId()
                                << " site=" << source->getSourceLoc()
                                << " base=" << base
                                << " marker=" << (values->walkMarker(base) != nullptr) << '\n';
            const bool batch = canImportFresh && fields.count() >= 16;
            for (NodeID id : fields)
            {
                const auto* object =
                    SVFUtil::dyn_cast<ObjVar>(svfir->getSVFVar(id));
                if (!object)
                    continue;
                const Variable content = adapter_.contentVariable(*object);
                if (needsWalkValue(*object, *values))
                {
                    // Materialize in a local source so a late field affects
                    // this predecessor even when another already defined it.
                    if (!walkSource)
                        walkSource = *values;
                    materializeWalkValue(*object, *walkSource);
                    const Variable from = memoryVariable(*object, *walkSource);
                    const Variable to = memoryVariable(*object, merged);
                    if (pulled.test_and_set(id))
                        merged.assignValueFrom(to, *walkSource, from);
                    else
                        merged.joinValueFrom(to, *walkSource, from);
                    continue;
                }
                if (reuseGuards)
                {
                    const auto guards = input->coordinateInitialization(content);
                    if (!guards.hasInitializedFacet() && !supportReader.test(id))
                        continue;
                    if (pulled.test_and_set(id))
                        importFresh(content, guards, batch);
                    else if (!pendingBounds.test(id) &&
                             !merged.retainsCanonicalBoxCoordinate(content, *input, guards))
                        merged.joinBoxCoordinateFrom(content, *input, content, guards);
                    continue;
                }

                if (!input->hasValue(content) && !supportReader.test(id))
                    continue;
                // Live objects use the same typed coordinate as the presence test.
                const auto location = adapter_.location(*object);
                const auto routedContent = [&](const State& state)
                {
                    return state.lifetimes().mayBeFreed(location)
                           ? memoryVariable(*object, state) : content;
                };
                const Variable from = sourceAllLive ? content : routedContent(*values);
                const Variable to = targetAllLive ? content : routedContent(merged);
                if (pulled.test_and_set(id))
                {
                    // CFG propagation starts with scalars and lifetimes. A
                    // first write to a canonical object still has default facets.
                    // Released objects may share BlackHole even across routes.
                    if (canImportFresh && id != blackHole && from == content && to == content)
                        importFresh(content, values->coordinateInitialization(content), batch);
                    else
                        merged.assignValueFrom(to, *values, from);
                }
                else if (!pendingBounds.test(id))
                {
                    const bool retained = canImportFresh && id != blackHole &&
                        from == content && to == content && merged.retainsCanonicalBoxCoordinate(
                            content, *values, values->coordinateInitialization(content));
                    if (!retained)
                        merged.joinValueFrom(to, *values, from);
                }

                // A redirected interval can become empty on assignment to
                // a different type. Later transfers must observe Bottom.
                if (canImportFresh && from.type() != to.type() && merged.isBottom())
                    canImportFresh = false;
            }
        }
        // A repeated ID on this edge joins the same object value with itself.
        // Materialize first-copy bounds before moving to the next source edge.
        if (!pendingBounds.empty() && !merged.isBottom())
        {
            boundIds.clear();
            boundIds.reserve(pendingBounds.count());
            for (NodeID id : pendingBounds)
                boundIds.push_back(id);
            merged.importFreshObjectBounds(*values, boundIds);
        }
    }
    // AE_PRE_SPAN: memory merges over 64 or more objects could be split by
    // object (route b); their time is reported separately.
    if (memoryStart > 0 && pulled.count() >= 64)
        pre::addSplittable(pre::spanClock() - memoryStart);
    if (!pulled.empty())
        memoryDefinitionSupport_.insert_or_assign(node, std::move(pulled));
    return true;
}

} // namespace SVF

void SVF::FullSparseAbstractInterpretation::ovlEnableTables()
{
    Base::ovlEnableTables();
    memoryDefinitionSupport_.enableOverlay();
}

void SVF::FullSparseAbstractInterpretation::actTake(const ICFGNode* node, ActTables& out)
{
    Base::actTake(node, out);
    const auto found = memoryDefinitionSupport_.find(node);
    if (found != memoryDefinitionSupport_.end())
    {
        out.support.emplace(std::move(found->second));
        memoryDefinitionSupport_.erase(node);
    }
}

void SVF::FullSparseAbstractInterpretation::actPut(const ICFGNode* node, ActTables& in)
{
    Base::actPut(node, in);
    if (in.support)
        memoryDefinitionSupport_.insert_or_assign(node, std::move(*in.support));
}

void SVF::FullSparseAbstractInterpretation::preDigestNode(const ICFGNode* node,
        std::vector<std::string>& lines) const
{
    Base::preDigestNode(node, lines);
    const auto found = std::as_const(memoryDefinitionSupport_).find(node);
    if (found == memoryDefinitionSupport_.end())
        return;
    std::vector<std::string> names;
    for (NodeID id : found->second)
        names.push_back(preObjectName(id));
    std::sort(names.begin(), names.end());
    std::string line = "M";
    for (const std::string& name : names)
        line += " " + name;
    lines.push_back(line);
}
