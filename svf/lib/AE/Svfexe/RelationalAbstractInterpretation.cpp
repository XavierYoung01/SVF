//===- RelationalAbstractInterpretation.cpp -- Packed Octagon overlay -----===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// Dense reference of the packed Octagon overlay (D-043, T-107 N4). The native
// interpreter computes every Box/Address value first; the overlay then updates
// the Octagon of the pack that owns the defined variable and intersects the
// Box values of that pack's members with the pack bounds. A statement the
// overlay cannot express relationally assigns its target the native Box value.
#include "AE/Svfexe/RelationalAbstractInterpretation.h"
#include "AE/Svfexe/FullSparseRelationalAbstractInterpretation.h"
#include "AE/Svfexe/AEWTO.h"
#include "AE/Svfexe/DuetPacking.h"
#include "AE/Svfexe/PublishedPacking.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/PAG.h"
#include "Util/Options.h"
#include "Util/SVFUtil.h"
#include "WPA/Andersen.h"

#include <algorithm>

using namespace SVF;

RelationalAbstractInterpretation::RelationalAbstractInterpretation() : rules_(adapter_) {}

AbstractInterpretation* SVF::makeRelationalInterpretation()
{
    const auto policy = RelationalOptions::Packing();
    if (RelationalOptions::ClosurePacking() && !RelationalOptions::Packing.canSet())
    {
        SVFUtil::errs() << "ae: choose either -ae-closure-packing or -ae-relational-packing\n";
        std::exit(2);
    }
    if (RelationalOptions::usesPublishedPacking() &&
            (RelationalOptions::DuetPackWidth.isSet() || !RelationalOptions::Demand().empty()))
    {
        SVFUtil::errs() << "ae: width and external demand-ledger options require -ae-relational-packing=legacy-duet-capped\n";
        std::exit(2);
    }
    if (policy == RelationalPackingPolicy::Impact && Options::AESparsity() != AbstractInterpretation::Sparse)
    {
        SVFUtil::errs() << "ae: Impact requires -ae-sparsity=sparse\n";
        std::exit(2);
    }
    switch (Options::AESparsity())
    {
    case AbstractInterpretation::Dense:
        return new RelationalAbstractInterpretation();
    case AbstractInterpretation::Sparse:
        return new FullSparseRelationalAbstractInterpretation();
    default:
        SVFUtil::errs() << "ae: -ae-relational supports -ae-sparsity=dense or sparse\n";
        std::exit(2);
    }
}


std::string RelationalAbstractInterpretation::describeMemoVariable(SVF::Variable variable) const
{
    std::string text = AbstractInterpretation::describeMemoVariable(variable);
    const auto& packs = rules_.packsOf(variable);
    if (packs.empty())
        return text + ":nopack";
    text += ":packs=";
    for (std::size_t index = 0; index < packs.size(); ++index)
        text += (index ? "/" : "") + std::to_string(packs[index]);
    return text;
}

void RelationalAbstractInterpretation::computePacks()
{
    if (RelationalOptions::usesPublishedPacking())
    {
        rules_.setPackingSource(packingSource_);
        rules_.setPacks(makePublishedDuetPacks(packingSource_));
        return;
    }
    DuetPacking duet(*svfir, adapter_, *preAnalysis->getPointerAnalysis());
    rules_.setPacks(duet.pack(RelationalOptions::DuetPackWidth(), RelationalOptions::ClosurePacking()));
    const auto& packs_ = rules_.packs();
    std::size_t coordinates = 0, largest = 0;
    for (std::size_t p = 0; p < packs_.size(); ++p)
    {
        coordinates += packs_[p].size();
        largest = std::max(largest, packs_[p].size());
    }
    const auto& stats = duet.statistics();
    SVFUtil::outs() << "AE_RELATIONAL_PACKS packs=" << packs_.size() << " coordinates=" << coordinates
                    << " largest=" << largest << " policy="
                    << (RelationalOptions::ClosurePacking() ? "closure" : "legacy-duet-capped")
                    << " width=" << (RelationalOptions::ClosurePacking() ? std::string("closure") :
                                     std::to_string(RelationalOptions::DuetPackWidth()))
                    << " events=" << stats.events << " eligible=" << stats.eligible
                    << " merges=" << stats.merges << " refused_by_width=" << stats.refusedByWidth << '\n';
    if (RelationalOptions::DumpPacks())
        for (std::size_t p = 0; p < packs_.size(); ++p)
        {
            SVFUtil::outs() << "AE_RELATIONAL_PACK " << p << ':';
            for (Variable v : packs_[p])
                SVFUtil::outs() << " v" << v.id();
            SVFUtil::outs() << '\n';
        }
}

void RelationalAbstractInterpretation::runOnModule()
{
    computePacks();
    Base::runOnModule();
    SVFUtil::outs() << "AE_RELATIONAL_TRANSFERS relational=" << relationalAssignments_
                    << " interval=" << intervalAssignments_ << " assumptions=" << assumptions_ << '\n';
    // Same metric as the sparse executor: stored pack values and their
    // constrained coordinates (here one value per pack per analysed node).
    std::size_t values = 0, coordinates = 0;
    for (const auto& [node, packs] : packTrace_)
    {
        (void)node;
        for (const auto& pack : packs)
        {
            ++values;
            coordinates += pack.supportVariables().size();
        }
    }
    SVFUtil::outs() << "AE_RELATIONAL_STORAGE nodes=" << packTrace_.size() << " versions_with_value=" << values
                    << " coordinates=" << coordinates << '\n';
}

RelationalAbstractInterpretation::PackState RelationalAbstractInterpretation::topPacks() const
{
    return PackState(rules_.packs().size(), OctagonDomain::top());
}

RelationalAbstractInterpretation::PackState& RelationalAbstractInterpretation::packsAt(const ICFGNode* node)
{
    auto it = packTrace_.find(node);
    if (it == packTrace_.end())
        it = packTrace_.emplace(node, topPacks()).first;
    return it->second;
}

void RelationalAbstractInterpretation::seedFromBox(PackState& packs, Variable variable, const State& box)
{
    const auto p = rules_.packOf(variable);
    if (!p)
        return;
    const Interval value = box.numericalMayBeUninitialized(variable) ? Interval::top() : box.interval(variable);
    if (value.isBottom() || value.isTop())
        packs[*p].forget(variable);
    else
        packs[*p].assignInterval(variable, value);
    ++intervalAssignments_;
}

SVF::Interval RelationalAbstractInterpretation::reduced(Variable variable, SVF::Interval native,
        const ICFGNode* node) const
{
    const auto p = rules_.packOf(variable);
    if (!p || native.isBottom())
        return native;
    const auto it = packTrace_.find(node);
    if (it == packTrace_.end())
        return native;
    const Interval bound = it->second[*p].bound(variable);
    if (bound.isTop())
        return native;
    native.meetWith(bound);
    return native;
}

SVF::Interval RelationalAbstractInterpretation::getInterval(const ValVar* var, const ICFGNode* node)
{
    const SVF::Interval native = Base::getInterval(var, node);
    if (!var || var->isPointer() || !adapter_.contains(*var))
        return native;
    return reduced(adapter_.variable(*var), native, node);
}

SVF::Interval RelationalAbstractInterpretation::getInterval(const ObjVar* var, const ICFGNode* node)
{
    const SVF::Interval native = Base::getInterval(var, node);
    if (!var || var->isPointer() || (RelationalOptions::ExternalGlobals() && externalGlobalObject(*var)))
        return native;
    return reduced(adapter_.contentVariable(*var), native, node);
}

void RelationalAbstractInterpretation::handleSVFStatement(const SVFStmt* stmt)
{
    if (isSyntheticByteTransferStore(stmt))
        return;
    Base::handleSVFStatement(stmt);
    const ICFGNode* node = stmt->getICFGNode();
    if (!node || abstractTrace_.count(node) == 0)
        return;
    State& box = ensureState(node);
    if (box.isBottom())
        return;
    PackState& packs = packsAt(node);

    if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(stmt))
    {
        const auto* pointer = SVFUtil::dyn_cast<ValVar>(store->getLHSVar());
        if (!pointer)
            return;
        const AddressSet targets = getAddressSet(pointer, node);
        if (targets.hasUnknownObject() || !targets.isFinite())
        {
            // An unknown target may be any packed memory cell.
            for (const auto& [variable, pack] : rules_.owners())
                if (!adapter_.value(variable))
                {
                    const ObjVar* object = svfir->getObjVar(variable.id());
                    if (object && SVFIRAdapter::isCompatibleIntegerAccess(*store->getRHSVar(), *object))
                        seedFromBox(packs, variable, box);
                    else
                    {
                        for (const auto p : pack)
                            packs[p].forget(variable);
                        ++intervalAssignments_;
                    }
                }
            return;
        }
        std::size_t count = 0;
        for (Location location : targets)
            count += location.isNull() ? 0 : 1;
        for (Location location : targets)
        {
            const ObjVar* object = location.isNull() ? nullptr : objectAt(location);
            if (!object)
                continue;
            const NodeBS overlapping = overlappingStoreCells(store->getRHSVar()->getType(), *object);
            if (!overlapping.empty())
            {
                for (NodeID id : overlapping)
                    if (const auto* affected = svfir->getObjVar(id))
                    {
                        const Variable content = adapter_.contentVariable(*affected);
                        if (const auto p = rules_.packOf(content))
                        {
                            packs[*p].forget(content);
                            ++intervalAssignments_;
                        }
                    }
                continue;
            }
            const Variable content = adapter_.contentVariable(*object);
            const auto p = rules_.packOf(content);
            if (!p)
                continue;
            if (!SVFIRAdapter::isCompatibleIntegerAccess(*store->getRHSVar(), *object))
            {
                packs[*p].forget(content);
                ++intervalAssignments_;
                continue;
            }
            const bool strong = count == 1 && canStrongStore(targets, *object, box);
            OctagonDomain written = packs[*p];
            if (const auto value = rules_.storeExpression(stmt, content, *p))
            {
                written.assign(content, *value);
                ++relationalAssignments_;
            }
            else
            {
                const Interval v = box.numericalMayBeUninitialized(content) ? Interval::top() : box.interval(content);
                if (v.isBottom() || v.isTop())
                    written.forget(content);
                else
                    written.assignInterval(content, v);
                ++intervalAssignments_;
            }
            packs[*p] = strong ? std::move(written) : packs[*p].join(written);
        }
        return;
    }

    if (const auto* phi = SVFUtil::dyn_cast<PhiStmt>(stmt))
    {
        // The merge already assigned the phi on each incoming edge.
        if (const auto p = rules_.packOf(phi->getRes()))
        return;
    }

    const SVFVar* target = nullptr;
    if (const auto* assign = SVFUtil::dyn_cast<AssignStmt>(stmt))
        target = assign->getLHSVar();
    else if (const auto* multi = SVFUtil::dyn_cast<MultiOpndStmt>(stmt))
        target = multi->getRes();
    else if (const auto* unary = SVFUtil::dyn_cast<UnaryOPStmt>(stmt))
        target = unary->getRes();
    const auto p = rules_.packOf(target);
    if (!p)
        return;
    const Variable variable = adapter_.variable(*SVFUtil::cast<ValVar>(target));

    std::optional<LinearExpression> value = rules_.expression(stmt, *p);
    bool incompatibleLoad = false;
    if (!value)
        if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(stmt))
        {
            const auto* pointer = SVFUtil::dyn_cast<ValVar>(load->getRHSVar());
            const AddressSet sources = pointer ? getAddressSet(pointer, node) : AddressSet::top();
            if (!sources.hasUnknownObject() && sources.isFinite())
            {
                const ObjVar* only = nullptr;
                std::size_t count = 0;
                for (Location location : sources)
                    if (!location.isNull())
                    {
                        ++count;
                        only = objectAt(location);
                        incompatibleLoad |= !only || !SVFIRAdapter::isCompatibleIntegerAccess(*target, *only) ||
                                            (RelationalOptions::ExternalGlobals() && externalGlobalObject(*only));
                    }
                if (count == 1 && only && !incompatibleLoad)
                {
                    const Variable content = adapter_.contentVariable(*only);
                    if (rules_.packOf(content) == p && !box.numericalMayBeUninitialized(content))
                        value = LinearExpression(content);
                }
            }
        }
    if (value && !box.numericalMayBeUninitialized(variable))
    {
        packs[*p].assign(variable, *value);
        ++relationalAssignments_;
        // Keep the natively computed bounds as well.
        const Interval native = box.interval(variable);
        if (!native.isTop() && !native.isBottom())
        {
            if (native.lower().isFinite())
                packs[*p].assume(greaterEqual(LinearExpression(variable),
                                              LinearExpression(native.lower().value())));
            if (native.upper().isFinite())
                packs[*p].assume(lessEqual(LinearExpression(variable),
                                           LinearExpression(native.upper().value())));
        }
    }
    else if (incompatibleLoad)
    {
        packs[*p].forget(variable);
        ++intervalAssignments_;
    }
    else
        seedFromBox(packs, variable, box);
}

void RelationalAbstractInterpretation::assumeEdge(const IntraCFGEdge* edge, PackState& packs)
{
    for (const auto& [pack, assumption] : rules_.branch(edge))
    {
        packs[pack].assume(assumption);
        ++assumptions_;
    }
}

void RelationalAbstractInterpretation::applyEdgePhis(const ICFGEdge* edge, const ICFGNode* target,
        PackState& packs)
{
    const ICFGNode* predecessor = edge->getSrcNode();
    const auto phis = rules_.edgePhis(edge, target);
    // Every phi of the block reads the pre-edge values (parallel assignment).
    for (const auto& [p, assignments] : phis.relational)
    {
        packs[p].assignParallel(assignments);
        relationalAssignments_ += assignments.size();
    }
    for (const auto& [packIndex, assignments] : phis.unary)
        for (const auto& [variable, operandValue] : assignments)
        {
            const auto* op = SVFUtil::dyn_cast<ValVar>(operandValue);
            const Interval value = op && !op->isPointer() && abstractTrace_.count(predecessor)
                                   ? Base::getInterval(op, predecessor) : Interval::top();
            auto& pack = packs[packIndex];
            if (value.isBottom() || value.isTop())
                pack.forget(variable);
            else
                pack.assignInterval(variable, value);
            ++intervalAssignments_;
        }
}

bool RelationalAbstractInterpretation::mergeStatesFromPredecessors(const ICFGNode* node)
{
    if (!Base::mergeStatesFromPredecessors(node))
    {
        packTrace_.erase(node);
        return false;
    }
    std::optional<PackState> merged;
    for (const ICFGEdge* edge : node->getInEdges())
    {
        const ICFGNode* predecessor = edge->getSrcNode();
        if (abstractTrace_.count(predecessor) == 0 || packTrace_.count(predecessor) == 0)
            continue;
        if (const auto* ret = SVFUtil::dyn_cast<RetCFGEdge>(edge))
        {
            (void)ret;
            const auto* returnSite = SVFUtil::dyn_cast<RetICFGNode>(node);
            if (!returnSite || (Options::HandleRecur() != TOP &&
                                abstractTrace_.count(returnSite->getCallICFGNode()) == 0))
                continue;
        }
        else if (!SVFUtil::isa<IntraCFGEdge>(edge) && !SVFUtil::isa<CallCFGEdge>(edge))
            continue;
        PackState source = packTrace_.at(predecessor);
        if (const auto* conditional = SVFUtil::dyn_cast<IntraCFGEdge>(edge))
            if (conditional->getCondition())
                assumeEdge(conditional, source);
        if (std::any_of(source.begin(), source.end(), [](const OctagonDomain& pack)
    {
        return pack.isBottom();
        }))
        continue;
        applyEdgePhis(edge, node, source);
        if (!merged)
            merged = std::move(source);
        else
            for (std::size_t p = 0; p < rules_.packs().size(); ++p)
                (*merged)[p] = (*merged)[p].join(source[p]);
    }
    packTrace_.insert_or_assign(node, merged ? std::move(*merged) : topPacks());
    return true;
}

bool RelationalAbstractInterpretation::entryOutputSame(const ICFGNode* entry)
{
    bool same = Base::entryOutputSame(entry);
    std::optional<PackState> now;
    if (const auto it = packTrace_.find(entry); it != packTrace_.end())
        now = it->second;
    auto& snapshot = entryPacks_[entry];
    bool packsSame = now.has_value() == snapshot.has_value() && (!now || now->size() == snapshot->size());
    for (std::size_t p = 0; packsSame && now && p < now->size(); ++p)
        packsSame = (*now)[p].isEquivalentTo((*snapshot)[p]) == CheckResult::True;
    if (!packsSame)
    {
        same = false;
        snapshot = std::move(now);
    }
    return same;
}

std::optional<AbstractInterpretation::ComponentInput>
RelationalAbstractInterpretation::probeComponentInput(const ICFGNode* node, bool exact)
{
    // The native probe merges (through mergeStatesFromPredecessors) and then
    // restores its own state; restore the node's pack state too.
    std::optional<PackState> saved;
    if (const auto it = packTrace_.find(node); it != packTrace_.end())
        saved = it->second;
    auto input = Base::probeComponentInput(node, exact);
    std::optional<PackState> merged;
    if (const auto it = packTrace_.find(node); input && it != packTrace_.end())
        merged = it->second;
    if (saved)
        packTrace_.insert_or_assign(node, std::move(*saved));
    else
        packTrace_.erase(node);
    if (!input)
        return input;
    // Covered only if the pack input is below the last executed visit's.
    const auto previous = componentPackInputs_.find(node);
    bool covered = previous != componentPackInputs_.end() && merged;
    if (covered)
        for (std::size_t p = 0; p < rules_.packs().size(); ++p)
            if ((exact ? (*merged)[p].isEquivalentTo(previous->second[p]) :
                         (*merged)[p].isSubsetOf(previous->second[p])) != CheckResult::True)
            {
                covered = false;
                break;
            }
    if (covered)
        return input;
    if (merged)
        componentPackInputs_[node] = std::move(*merged);
    else
        componentPackInputs_.erase(node);
    return std::nullopt;
}

std::unique_ptr<SVF::AbstractDomain> RelationalAbstractInterpretation::cloneCycleHeadState(
    const ICFGCycleWTO* cycle)
{
    auto clone = Base::cloneCycleHeadState(cycle);
    cycleSnapshots_[clone.get()] = packsAt(cycle->head()->getICFGNode());
    return clone;
}

bool RelationalAbstractInterpretation::equalPacks(const PackState& left, const PackState& right) const
{
    if (left.size() != right.size())
        return false;
    for (std::size_t p = 0; p < left.size(); ++p)
        if (left[p].isEquivalentTo(right[p]) != CheckResult::True)
            return false;
    return true;
}

bool RelationalAbstractInterpretation::widenCycleState(const SVF::AbstractDomain& previous,
        const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const bool boxFixpoint = Base::widenCycleState(previous, current, cycle);
    const ICFGNode* head = cycle->head()->getICFGNode();
    const PackState before = cycleSnapshots_.count(&previous) ? cycleSnapshots_.at(&previous) : packsAt(head);
    const PackState after = cycleSnapshots_.count(&current) ? cycleSnapshots_.at(&current) : packsAt(head);
    PackState widened(rules_.packs().size(), OctagonDomain::top());
    for (std::size_t p = 0; p < rules_.packs().size(); ++p)
        widened[p] = before[p].widen(after[p]);
    const bool packFixpoint = equalPacks(widened, before);
    packTrace_.insert_or_assign(head, widened);
    cycleSnapshots_.erase(&previous);
    cycleSnapshots_.erase(&current);
    return boxFixpoint && packFixpoint;
}

bool RelationalAbstractInterpretation::narrowCycleState(const SVF::AbstractDomain& previous,
        const SVF::AbstractDomain& current, const ICFGCycleWTO* cycle)
{
    const bool boxFixpoint = Base::narrowCycleState(previous, current, cycle);
    const ICFGNode* head = cycle->head()->getICFGNode();
    const PackState before = cycleSnapshots_.count(&previous) ? cycleSnapshots_.at(&previous) : packsAt(head);
    const PackState after = cycleSnapshots_.count(&current) ? cycleSnapshots_.at(&current) : packsAt(head);
    PackState narrowed(rules_.packs().size(), OctagonDomain::top());
    for (std::size_t p = 0; p < rules_.packs().size(); ++p)
        narrowed[p] = before[p].narrow(after[p]);
    const bool packFixpoint = equalPacks(narrowed, before);
    packTrace_.insert_or_assign(head, narrowed);
    cycleSnapshots_.erase(&previous);
    cycleSnapshots_.erase(&current);
    return boxFixpoint && packFixpoint;
}

void RelationalAbstractInterpretation::handleExtCall(const CallICFGNode* call)
{
    Base::handleExtCall(call);
    if (abstractTrace_.count(call) == 0)
        return;
    // An external model may write any packed memory cell or the result.
    State& box = ensureState(call);
    PackState& packs = packsAt(call);
    for (const auto& [variable, pack] : rules_.owners())
        if (!adapter_.value(variable))
            seedFromBox(packs, variable, box);
    if (const auto* result = call->getRetICFGNode() ? call->getRetICFGNode()->getActualRet() : nullptr)
        if (const auto p = rules_.packOf(result))
            seedFromBox(packs, adapter_.variable(*SVFUtil::cast<ValVar>(result)), box);
}

void RelationalAbstractInterpretation::skipRecursionWithTop(const CallICFGNode* call)
{
    Base::skipRecursionWithTop(call);
    // The Top summary may change any packed value; restart from the Box values.
    for (const ICFGNode* node : {static_cast<const ICFGNode*>(call),
                                 static_cast<const ICFGNode*>(call->getRetICFGNode())})
        if (node && abstractTrace_.count(node))
        {
            PackState& packs = packsAt(node);
            packs = topPacks();
            const State& box = abstractTrace_.at(node);
            for (const auto& [variable, pack] : rules_.owners())
            {
                (void)pack;
                seedFromBox(packs, variable, box);
            }
        }
}

void RelationalAbstractInterpretation::resetAbstractState(const ICFGNode* node)
{
    Base::resetAbstractState(node);
    packTrace_.insert_or_assign(node, topPacks());
}

void RelationalAbstractInterpretation::copyAbstractState(const ICFGNode* source,
        const ICFGNode* destination)
{
    Base::copyAbstractState(source, destination);
    const auto it = packTrace_.find(source);
    packTrace_.insert_or_assign(destination, it != packTrace_.end() ? it->second : topPacks());
}
