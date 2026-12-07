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

#include "Graphs/SVFG.h"
#include "Graphs/SparseObjGraph.h"
#include "MSSA/SVFGBuilder.h"
#include "Graphs/PAG.h"
#include "Util/CommandLine.h"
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

static const Option<bool> ControlTableOption(
    "ae-control-table",
    "Full-sparse merges read each predecessor's control facts (existence, bottom, lifetimes) "
    "from a journaled table that control steps fill before visits (DESIGN.md section 7, P2)",
    false);

SemiSparseAbstractInterpretation::SemiSparseAbstractInterpretation()
{
    preAnalysis->initCycleValVars();
}

const ICFGNode* SemiSparseAbstractInterpretation::getICFGNode(const ValVar* var) const
{
    if (!var->getICFGNode())
        return icfg->getGlobalICFGNode();
    if (SVFUtil::isa<CallICFGNode>(var->getICFGNode()) && SVFUtil::isa<RetValPN>(var))
        return SVFUtil::cast<CallICFGNode>(var->getICFGNode())->getRetICFGNode();
    return var->getICFGNode();
}

SVF::Interval SemiSparseAbstractInterpretation::getInterval(const ValVar* var, const ICFGNode*)
{
    return Base::getInterval(var, getICFGNode(var));
}

SVF::Interval SemiSparseAbstractInterpretation::getDefinedInterval(const ValVar* var, const ICFGNode*)
{
    return Base::getDefinedInterval(var, getICFGNode(var));
}

SVF::AddressSet SemiSparseAbstractInterpretation::getAddressSet(const ValVar* var, const ICFGNode*)
{
    return Base::getAddressSet(var, getICFGNode(var));
}

bool SemiSparseAbstractInterpretation::hasAbsValue(const ValVar* var, const ICFGNode*) const
{
    return Base::hasAbsValue(var, getICFGNode(var));
}

bool SemiSparseAbstractInterpretation::numericalValueMayBeUninitialized(const ValVar* var, const ICFGNode*) const
{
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

bool SemiSparseAbstractInterpretation::mergeStatesFromPredecessors(const ICFGNode* node)
{
    if (controlOn_)
        return mergeFromControl(node);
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
            if (!isBranchEdgeFeasibleAt(branch, predecessor)) continue;
            State incoming = state(predecessor);
            collectBranchRefinement(branch, incoming);
            merged.joinWith(propagatedState(incoming));
        }
        else
            merged.joinWith(propagatedState(state(predecessor)));
        hasFeasiblePredecessor = true;
    }
    if (hasFeasiblePredecessor)
        updateFlowState(node, std::move(merged));
    return hasFeasiblePredecessor;
}

SemiSparseAbstractInterpretation::ControlFacts
SemiSparseAbstractInterpretation::factsOf(const State& state)
{
    ControlFacts facts;
    facts.bottom = state.isBottom();
    if (!facts.bottom)
        facts.lifetimes = state.lifetimes();
    return facts;
}

SemiSparseAbstractInterpretation::State
SemiSparseAbstractInterpretation::factsState(const ControlFacts& facts) const
{
    if (facts.bottom)
        return bottomState();
    State result = topState();
    result.lifetimes() = facts.lifetimes;
    return result;
}

std::optional<SemiSparseAbstractInterpretation::ControlFacts>
SemiSparseAbstractInterpretation::controlOf(const ICFGNode* node) const
{
    const auto it = control_.find(node);
    if (it == control_.end())
        return std::nullopt;
    return it->second;
}

void SemiSparseAbstractInterpretation::syncControl()
{
    if (!controlOn_)
        return;
    // Unconditional writes: a value-equal rewrite does not invalidate a
    // reader, since the control table compares values.
    for (const ICFGNode* node : abstractTrace_.takeDirty())
    {
        const auto it = std::as_const(abstractTrace_).find(node);
        if (it == abstractTrace_.end())
            control_.erase(node);
        else
            control_.insert_or_assign(node, factsOf(it->second));
    }
}

SemiSparseAbstractInterpretation::EdgeFlow
SemiSparseAbstractInterpretation::computeEdgeFlow(const IntraCFGEdge* edge, const ICFGNode* predecessor)
{
    EdgeFlow flow;
    // Committed tables agree on existence: control facts and the trace are
    // synced at every boundary, and a prediction is replaced by the visit
    // that follows its step. A speculative event can still see a predicted
    // entry before the predecessor's state; that pair fails its commit
    // check, so the value returned here is never used. Without threads it
    // cannot happen (control_inconsistent, expected 0).
    if (!hasAbsState(predecessor))
    {
        ++controlInconsistent_;
        return flow;
    }
    if (!isBranchEdgeFeasibleAt(edge, predecessor))
        return flow;
    // The refinement's result is ignored, as in v2.2's merge: an edge refined
    // to empty still reaches the node.
    State incoming = state(predecessor);
    collectBranchRefinement(edge, incoming);
    flow.feasible = true;
    flow.facts = factsOf(incoming);
    return flow;
}

bool SemiSparseAbstractInterpretation::mergeFromControl(const ICFGNode* node)
{
    syncControl();
    // A visit that follows its node's control step reads the conditional
    // edges' flow from it; any other merge (cycle heads) computes it.
    const bool controlled = controlledNode() == node;
    State merged = bottomState();
    bool hasFeasiblePredecessor = false;
    for (const ICFGEdge* edge : node->getInEdges())
    {
        const ICFGNode* predecessor = edge->getSrcNode();
        const auto facts = controlOf(predecessor);
        if (!facts) continue;
        const auto* branch = SVFUtil::dyn_cast<IntraCFGEdge>(edge);
        if (!branch && !SVFUtil::isa<CallCFGEdge>(edge) && !SVFUtil::isa<RetCFGEdge>(edge)) continue;
        if (SVFUtil::isa<RetCFGEdge>(edge) && Options::HandleRecur() != TOP &&
                !controlOf(SVFUtil::cast<RetICFGNode>(node)->getCallICFGNode())) continue;
        if (branch && branch->getCondition())
        {
            EdgeFlow flow;
            const auto found = controlled ? std::as_const(edgeFlow_).find(edge) : edgeFlow_.end();
            if (found != edgeFlow_.end())
                flow = found->second;
            else
            {
                if (controlled)
                    ++edgeFlowMissing_;
                flow = computeEdgeFlow(branch, predecessor);
            }
            if (!flow.feasible) continue;
            merged.joinWith(factsState(flow.facts));
        }
        else
            merged.joinWith(factsState(*facts));
        hasFeasiblePredecessor = true;
    }
    if (hasFeasiblePredecessor)
        updateFlowState(node, std::move(merged));
    return hasFeasiblePredecessor;
}

void SemiSparseAbstractInterpretation::controlStep(const ICFGNode* node)
{
    ++controlSteps_;
    syncControl();
    // The merge's predecessor loop on control facts, predicting the node's
    // facts as if its transfer changed none of them. A visit that changes
    // them rewrites the entry at its sync, and a reader of the prediction
    // then fails its check.
    bool reached = false;
    std::optional<SVF::LifetimeDomain> lifetimes;
    const auto contribute = [&](const ControlFacts& facts)
    {
        reached = true;
        if (facts.bottom)
            return;
        if (!lifetimes)
            lifetimes = facts.lifetimes;
        else
            lifetimes->joinWith(facts.lifetimes);
    };
    for (const ICFGEdge* edge : node->getInEdges())
    {
        const ICFGNode* predecessor = edge->getSrcNode();
        const auto facts = controlOf(predecessor);
        const auto* branch = SVFUtil::dyn_cast<IntraCFGEdge>(edge);
        if (branch && branch->getCondition())
        {
            // Written for every conditional in-edge, so a visit never reads
            // a class left by an earlier step.
            const EdgeFlow flow = facts ? computeEdgeFlow(branch, predecessor) : EdgeFlow{};
            edgeFlow_.insert_or_assign(edge, flow);
            if (flow.feasible)
                contribute(flow.facts);
            continue;
        }
        if (!facts) continue;
        if (!branch && !SVFUtil::isa<CallCFGEdge>(edge) && !SVFUtil::isa<RetCFGEdge>(edge)) continue;
        if (SVFUtil::isa<RetCFGEdge>(edge) && Options::HandleRecur() != TOP &&
                !controlOf(SVFUtil::cast<RetICFGNode>(node)->getCallICFGNode())) continue;
        contribute(*facts);
    }
    // Without a feasible predecessor the merge fails and the node keeps its
    // state, so its entry stays.
    if (!reached)
        return;
    ControlFacts predicted;
    predicted.bottom = !lifetimes;
    if (lifetimes)
        predicted.lifetimes = std::move(*lifetimes);
    control_.insert_or_assign(node, std::move(predicted));
}

void SemiSparseAbstractInterpretation::reportControl(const char* label)
{
    if (!controlOn_)
        return;
    SVFUtil::outs() << "AE_CONTROL pass=" << label << " steps=" << controlSteps_.load()
                    << " edge_flow_missing=" << edgeFlowMissing_.load()
                    << " control_inconsistent=" << controlInconsistent_.load()
                    << " late_dirty=" << summary::lateDirty().load() << '\n';
}

void SemiSparseAbstractInterpretation::clearControl()
{
    control_.clear();
    edgeFlow_.clear();
    abstractTrace_.clearDirty();
}

void SemiSparseAbstractInterpretation::collectComponentScalarInputs(
    const ICFGNode* node, State& input)
{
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
    for (const SVFStmt* statement : node->getSVFStmts())
    {
        if (const auto* branch = SVFUtil::dyn_cast<BranchStmt>(statement))
            copyValue(branch->getCondition());
        else if (const auto* multi = SVFUtil::dyn_cast<MultiOpndStmt>(statement))
            for (u32_t index = 0; index < multi->getOpVarNum(); ++index)
                copyValue(multi->getOpVar(index));
        else
            copyValue(statement->getSrcNode());

        if (const auto* gep = SVFUtil::dyn_cast<GepStmt>(statement))
            for (const auto& offset : gep->getOffsetVarAndGepTypePairVec())
                copyValue(offset.first);
    }
}

std::unique_ptr<SVF::AbstractDomain>
SemiSparseAbstractInterpretation::cloneCycleHeadState(const ICFGCycleWTO* cycle)
{
    State snapshot = state(cycle->head()->getICFGNode());
    forgetScalarValues(snapshot);
    for (const ValVar* var : preAnalysis->getCycleValVars(cycle))
    {
        const ICFGNode* defSite = var->getICFGNode();
        if (!defSite || !hasAbsValue(var, defSite) || !adapter_.contains(*var)) continue;
        assignValue(snapshot, adapter_.variable(*var), getInterval(var, defSite), getAddressSet(var, defSite));
    }
    return std::make_unique<State>(std::move(snapshot));
}

void SemiSparseAbstractInterpretation::scatterCycleValues(const State& snapshot, const ICFGNode* node)
{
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
    // Only full-sparse merges reduce a predecessor to its control facts.
    controlOn_ = ControlTableOption();
    abstractTrace_.trackDirty(controlOn_);
}

FullSparseAbstractInterpretation::~FullSparseAbstractInterpretation() = default;

void FullSparseAbstractInterpretation::addNodeReadHints(const ICFGNode* node,
        std::vector<std::uint32_t>& reads)
{
    Base::addNodeReadHints(node, reads);
    for (const auto* edge : objRoutes_->getInputs(node))
    {
        const auto* source = edge->getSrcNode();
        reads.push_back(source->getICFGNode()->getId());
        if (source->branch)
            reads.push_back(source->branch->getSrcNode()->getId());
    }
}

FullSparseAbstractInterpretation::State FullSparseAbstractInterpretation::
propagatedState(const State& source) const
{
    if (source.isBottom())
        return bottomState();
    State result = topState();
    result.lifetimes() = source.lifetimes();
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
FullSparseAbstractInterpretation::probeComponentInput(const ICFGNode* node)
{
    const auto oldSupport = std::as_const(memoryDefinitionSupport_).find(node);
    std::optional<NodeBS> support;
    if (oldSupport != memoryDefinitionSupport_.end())
        support = oldSupport->second;
    auto input = Base::probeComponentInput(node);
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
    if (input.memorySupport.empty())
        memoryDefinitionSupport_.erase(node);
    else
        memoryDefinitionSupport_.insert_or_assign(node, std::move(input.memorySupport));
    Base::installComponentInput(node, std::move(input));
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
            if (!isBranchEdgeFeasibleAt(sourceNode->branch, source))
                continue;
            refined = *input;
            if (!collectBranchRefinement(sourceNode->branch, *refined))
                continue;
            values = &*refined;
        }
        const auto& support =
            source == node ? previousSupport : memoryDefinitionSupport_[source];
        const bool sourceAllLive = values->lifetimes().isBottom();
        bool canImportFresh = merged.canImportFreshBoxFrom(*values);
        const bool reuseGuards = canImportFresh && values == input &&
                                 sourceAllLive && targetAllLive;
        NodeBS pendingBounds;
        const auto importFresh = [&](Variable content,
                                     State::CoordinateInitialization guards, bool batch)
        {
            if (merged.importFreshBoxCoordinate(content, *values, guards, batch) && batch)
                pendingBounds.set(content.id());
        };
        for (NodeID base : edge->getBases())
        {
            const auto& fields = svfir->getAllFieldsObjVars(svfir->getBaseObject(base));
            const bool batch = canImportFresh && fields.count() >= 16;
            for (NodeID id : fields)
            {
                const auto* object =
                    SVFUtil::dyn_cast<ObjVar>(svfir->getSVFVar(id));
                if (!object)
                    continue;
                const Variable content = adapter_.contentVariable(*object);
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
