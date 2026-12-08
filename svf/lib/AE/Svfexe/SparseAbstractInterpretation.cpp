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

namespace SVF
{

// AE_READ_CHECK (diagnostic, Room #3045/#3049/#3072; ported from the
// pre-scheduled runtime, e6264039): each scalar read during a node's transfer
// or its predecessor merge (TransferScope) must be defined at the node or be on
// the node's NodeScalarReads list, the list the memo key is built from. Only
// reads inside the memo probe's head merge and input installs are muted: their
// result is the key itself. It sees only reads through the five SemiSparse
// getters (getInterval, getDefinedInterval, getAddressSet, hasAbsValue,
// numericalValueMayBeUninitialized), so "0 misses" covers only those. Prints AE_READ_MISS once per (node,
// variable) and AE_READ_CHECK totals at exit.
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
static std::set<std::pair<NodeID, NodeID>> seen;
static std::map<std::string, std::size_t> kinds;
static std::uint64_t reads = 0, misses = 0;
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
                     static_cast<unsigned long long>(reads), static_cast<unsigned long long>(misses), seen.size());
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
    ++readcheck::reads;
    if (var->getICFGNode() == node || getICFGNode(var) == node || !adapter_.contains(*var))
        return;
    // A value the node's own statements define (e.g. a RetPE's destination,
    // whose ValVar names the call node) is an output, not an input.
    for (const SVFStmt* definition : var->getInEdges())
        if (definition->getICFGNode() == node)
            return;
    bool listed = false;
    forEachScalarRead(*icfg, node, &AbstractInterpretation::nullComparisonOperand,
                      [&](const SVFVar* read, ScalarRead kind, const ICFGNode*)
    {
        if (listed || read != var)
            return;
        if (kind == ScalarRead::AllocationSize && !allocationSizeStateEnabled())
            return;
        listed = true;
    });
    if (listed)
        return;
    ++readcheck::misses;
    const SVFStmt* definition = var->getInEdges().empty() ? nullptr : *var->getInEdges().begin();
    const std::string shape = readcheck::nodeShape(node);
    const std::string kind = shape + " <- " + (definition ? readcheck::statementName(definition) : "none") +
                             (reader == node ? "" : " (reader elsewhere)");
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
    readCheck(var, reader);
    return Base::getInterval(var, getICFGNode(var));
}

SVF::Interval SemiSparseAbstractInterpretation::getDefinedInterval(const ValVar* var, const ICFGNode* reader)
{
    readCheck(var, reader);
    return Base::getDefinedInterval(var, getICFGNode(var));
}

SVF::AddressSet SemiSparseAbstractInterpretation::getAddressSet(const ValVar* var,
        const ICFGNode* use)
{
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
    readCheck(var, reader);
    return Base::hasAbsValue(var, getICFGNode(var));
}

bool SemiSparseAbstractInterpretation::numericalValueMayBeUninitialized(const ValVar* var, const ICFGNode* reader) const
{
    readCheck(var, reader);
    return Base::numericalValueMayBeUninitialized(var, getICFGNode(var));
}

void SemiSparseAbstractInterpretation::updateValue(const ValVar* var,
        const SVF::Interval& interval, const SVF::AddressSet& addresses, const ICFGNode* node)
{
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
        for (SVF::Variable var : scalarVariables(old->second))
            incoming.assignValueFrom(var, old->second, var);
    abstractTrace_.insert_or_assign(node, std::move(incoming));
}

void SemiSparseAbstractInterpretation::copyAbstractState(const ICFGNode* source, const ICFGNode* destination)
{
    State incoming = state(source);
    forgetScalarValues(incoming);
    updateFlowState(destination, std::move(incoming));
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
    TransferScope transfer(transferNode_, node);
    State merged = bottomState();
    bool hasFeasiblePredecessor = false;
    for (const ICFGEdge* edge : node->getInEdges())
    {
        const ICFGNode* predecessor = edge->getSrcNode();
        if (!hasAbsState(predecessor)) continue;
        const auto* branch = SVFUtil::dyn_cast<IntraCFGEdge>(edge);
        if (!branch && !SVFUtil::isa<CallCFGEdge>(edge) && !SVFUtil::isa<RetCFGEdge>(edge)) continue;
        if (SVFUtil::isa<RetCFGEdge>(edge) && Options::HandleRecur() != TOP &&
                !hasAbsState(SVFUtil::cast<RetICFGNode>(node)->getCallICFGNode())) continue;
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
    // shared with the pre-scheduled runtime's read sets), filtered by kind. A
    // select's condition and a phi's edge guards were missing (Room #3033).
    const bool includeTransferOperands = ComponentMemoTransferOperands();
    forEachScalarRead(*icfg, node, &AbstractInterpretation::nullComparisonOperand,
                      [&](const SVFVar* operand, ScalarRead kind, const ICFGNode*)
    {
        if ((kind == ScalarRead::StoreTarget || kind == ScalarRead::CallArgument) && !includeTransferOperands)
            return;
        if (kind == ScalarRead::AllocationSize && !allocationSizeStateEnabled())
            return;
        copyValue(operand);
    });
}

std::unique_ptr<SVF::AbstractDomain>
SemiSparseAbstractInterpretation::cloneCycleHeadState(const ICFGCycleWTO* cycle)
{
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
            updateValue(var, snapshot.interval(variable), snapshot.addressSet(variable), node);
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

FullSparseAbstractInterpretation::FullSparseAbstractInterpretation()
{
    SVFGBuilder builder(true);
    builder.buildFullSVFG(preAnalysis->getPointerAnalysis());
    objRoutes_ = std::make_unique<SparseObjGraph>(
                     *builder.getSVFG(), *icfg, *preAnalysis->getPointerAnalysis(),
                     *svfir);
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
        for (const auto& [location, variable] : adapter_.memoryLayout().cells())
        {
            (void)variable;
            record(location);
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
    // The head's merge result is the key itself, so its reads need no listing.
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

void FullSparseAbstractInterpretation::collectComponentRouteInputs(const ICFGNode* node,
        const Set<const ICFGNode*>& inside, ComponentRoutes& inputs)
{
    for (const auto* edge : objRoutes_->getInputs(node))
    {
        const auto* source = edge->getSrcNode()->getICFGNode();
        if (inside.count(source) || inputs.count(source->getId()) || !hasAbsState(source))
            continue;
        auto sourceState = state(source);
        collectComponentScalarInputs(source, sourceState);
        const auto support = std::as_const(memoryDefinitionSupport_).find(source);
        inputs.emplace(source->getId(), ComponentRouteInput{std::move(sourceState),
                       support == memoryDefinitionSupport_.end() ? NodeBS{} : support->second});
    }
}

bool FullSparseAbstractInterpretation::lacksMemoryRoute(
    const ObjVar& object, const ICFGNode* node, const State& box) const
{
    if (box.isBottom() || box.hasValue(memoryVariable(object, box)) ||
            svfir->isNullOrBlkObj(object.getId()))
        return false;
    const auto& supports = std::as_const(memoryDefinitionSupport_);
    const auto accepted = supports.find(node);
    if (accepted != supports.end() && accepted->second.test(object.getId()))
        return false;
    // A missing cell at a sparse read can also be ordinary uninitialized
    // storage. Require an incoming route that could supply its definition.
    const auto* base = staticMemoryCell(object).base;
    if (!base)
        return false;
    for (const auto* edge : objRoutes_->getInputs(node))
    {
        const auto* origin = edge->getSrcNode()->getICFGNode();
        if (origin == node || !edge->getBases().test(base->getId()))
            continue;
        const auto source = supports.find(origin);
        if (source != supports.end() && source->second.test(object.getId()))
            return true;
        // Room #2709 U1: model writes (updateMemoryValue: string and scanf
        // models, hosted argv, loop and recursion Top) leave a value without
        // recording support. An origin holding a value can also supply it.
        if (hasAbsState(origin))
        {
            const State& before = state(origin);
            if (!before.isBottom() && before.hasValue(memoryVariable(object, before)))
                return true;
        }
    }
    return false;
}

bool FullSparseAbstractInterpretation::mergeStatesFromPredecessors(
    const ICFGNode* node)
{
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
    State& merged = ensureState(node);
    NodeBS pulled;
    static const bool traceWalkRoutes = std::getenv("AE_WALK_VALUES") != nullptr;
    const auto& statements = node->getSVFStmts();
    const bool traceLoad = traceWalkRoutes && std::any_of(statements.begin(), statements.end(),
        [](const SVFStmt* statement) { return SVFUtil::isa<LoadStmt>(statement); });
    std::vector<std::uint32_t> boundIds;
    const bool targetAllLive = merged.lifetimes().isBottom();
    const NodeID blackHole = svfir->getBlackHoleNode();
    for (const auto* edge : edges)
    {
        const auto* sourceNode = edge->getSrcNode();
        const ICFGNode* source = sourceNode->getICFGNode();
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
        const auto& support =
            source == node ? previousSupport : memoryDefinitionSupport_[source];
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
                    if (!guards.hasInitializedFacet() && !support.test(id))
                        continue;
                    if (pulled.test_and_set(id))
                        importFresh(content, guards, batch);
                    else if (!pendingBounds.test(id) &&
                             !merged.retainsCanonicalBoxCoordinate(content, *input, guards))
                        merged.joinBoxCoordinateFrom(content, *input, content, guards);
                    continue;
                }

                if (!input->hasValue(content) && !support.test(id))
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
    if (!pulled.empty())
        memoryDefinitionSupport_.insert_or_assign(node, std::move(pulled));
    return true;
}

} // namespace SVF
