//===- RelationalAbstractInterpretation.cpp -- Packed Octagon overlay -----===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// Dense reference of the packed Octagon overlay (D-043, T-107 N4). The native
// interpreter computes every Box/Address value first; the overlay then updates
// the Octagon of the pack that owns the defined variable and intersects the
// Box values of that pack's members with the pack bounds. A statement the
// overlay cannot express relationally assigns its target the native Box value.
#include "AE/Svfexe/RelationalAbstractInterpretation.h"
#include "AE/Svfexe/AEWTO.h"
#include "AE/Svfexe/DuetPacking.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/PAG.h"
#include "Util/Options.h"
#include "Util/SVFUtil.h"
#include "WPA/Andersen.h"

#include <algorithm>

using namespace SVF;

RelationalAbstractInterpretation::RelationalAbstractInterpretation() = default;

AbstractInterpretation* SVF::makeRelationalInterpretation()
{
    if (Options::AESparsity() != AbstractInterpretation::Dense)
    {
        SVFUtil::errs() << "ae: -ae-relational supports only -ae-sparsity=dense so far (T-107 N4)\n";
        std::exit(2);
    }
    return new RelationalAbstractInterpretation();
}

void RelationalAbstractInterpretation::computePacks()
{
    DuetPacking duet(*svfir, adapter_, *preAnalysis->getPointerAnalysis());
    packs_ = duet.pack(RelationalOptions::DuetPackWidth());
    owner_.clear();
    std::size_t coordinates = 0, largest = 0;
    for (std::size_t p = 0; p < packs_.size(); ++p)
    {
        for (Variable v : packs_[p])
            owner_.emplace(v, p);
        coordinates += packs_[p].size();
        largest = std::max(largest, packs_[p].size());
    }
    const auto& stats = duet.statistics();
    SVFUtil::outs() << "AE_RELATIONAL_PACKS packs=" << packs_.size() << " coordinates=" << coordinates
                    << " largest=" << largest << " width=" << RelationalOptions::DuetPackWidth()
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
}

RelationalAbstractInterpretation::PackState RelationalAbstractInterpretation::topPacks() const
{
    return PackState(packs_.size(), OctagonDomain::top());
}

RelationalAbstractInterpretation::PackState& RelationalAbstractInterpretation::packsAt(const ICFGNode* node)
{
    auto it = packTrace_.find(node);
    if (it == packTrace_.end())
        it = packTrace_.emplace(node, topPacks()).first;
    return it->second;
}

std::optional<std::size_t> RelationalAbstractInterpretation::packOf(Variable variable) const
{
    const auto it = owner_.find(variable);
    if (it == owner_.end())
        return std::nullopt;
    return it->second;
}

std::optional<std::size_t> RelationalAbstractInterpretation::packOf(const SVFVar* value) const
{
    const auto* v = value ? SVFUtil::dyn_cast<ValVar>(value) : nullptr;
    if (!v || v->isPointer() || !adapter_.contains(*v))
        return std::nullopt;
    return packOf(adapter_.variable(*v));
}

std::optional<LinearExpression> RelationalAbstractInterpretation::operand(const SVFVar* value,
        std::size_t pack) const
{
    if (const auto* constant = value ? SVFUtil::dyn_cast<ConstIntValVar>(value) : nullptr)
        return LinearExpression(SVFIRAdapter::integerConstant(*constant));
    const auto p = packOf(value);
    if (!p || *p != pack)
        return std::nullopt;
    return LinearExpression(adapter_.variable(*SVFUtil::cast<ValVar>(value)));
}

std::optional<LinearExpression> RelationalAbstractInterpretation::expression(const SVFStmt* stmt,
        std::size_t pack) const
{
    if (const auto* copy = SVFUtil::dyn_cast<CopyStmt>(stmt))
    {
        // Only value-preserving integer copies keep a relation.
        if (copy->getCopyKind() != CopyStmt::COPYVAL && copy->getCopyKind() != CopyStmt::SEXT)
            return std::nullopt;
        return operand(copy->getRHSVar(), pack);
    }
    if (const auto* binary = SVFUtil::dyn_cast<BinaryOPStmt>(stmt))
    {
        const auto lhs = operand(binary->getOpVar(0), pack);
        const auto rhs = operand(binary->getOpVar(1), pack);
        if (!lhs || !rhs)
            return std::nullopt;
        switch (binary->getOpcode())
        {
        case BinaryOPStmt::Add:
            return *lhs + *rhs;
        case BinaryOPStmt::Sub:
            return *lhs - *rhs;
        case BinaryOPStmt::Mul:
            if (lhs->terms().empty())
                return *rhs * lhs->constant();
            if (rhs->terms().empty())
                return *lhs * rhs->constant();
            return std::nullopt;
        default:
            return std::nullopt;
        }
    }
    if (const auto* call = SVFUtil::dyn_cast<CallPE>(stmt))
    {
        // A formal shared by several call sites joins different contexts.
        if (call->getOpVarNum() != 1)
            return std::nullopt;
        return operand(call->getOpVar(0), pack);
    }
    if (const auto* ret = SVFUtil::dyn_cast<RetPE>(stmt))
        return operand(ret->getRHSVar(), pack);
    return std::nullopt;
}

void RelationalAbstractInterpretation::seedFromBox(PackState& packs, Variable variable, const State& box)
{
    const auto p = packOf(variable);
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
    const auto p = packOf(variable);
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
    if (!var || var->isPointer())
        return native;
    return reduced(adapter_.contentVariable(*var), native, node);
}

void RelationalAbstractInterpretation::handleSVFStatement(const SVFStmt* stmt)
{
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
            for (const auto& [variable, pack] : owner_)
                if (!adapter_.value(variable))
                {
                    seedFromBox(packs, variable, box);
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
            const Variable content = adapter_.contentVariable(*object);
            const auto p = packOf(content);
            if (!p)
                continue;
            const bool strong = count == 1 && canStrongStore(targets, *object, box);
            OctagonDomain written = packs[*p];
            if (const auto value = operand(store->getRHSVar(), *p))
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
        if (const auto p = packOf(phi->getRes()))
        return;
    }

    const SVFVar* target = nullptr;
    if (const auto* assign = SVFUtil::dyn_cast<AssignStmt>(stmt))
        target = assign->getLHSVar();
    else if (const auto* multi = SVFUtil::dyn_cast<MultiOpndStmt>(stmt))
        target = multi->getRes();
    else if (const auto* unary = SVFUtil::dyn_cast<UnaryOPStmt>(stmt))
        target = unary->getRes();
    const auto p = packOf(target);
    if (!p)
        return;
    const Variable variable = adapter_.variable(*SVFUtil::cast<ValVar>(target));

    std::optional<LinearExpression> value = expression(stmt, *p);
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
                    }
                if (count == 1 && only)
                {
                    const Variable content = adapter_.contentVariable(*only);
                    if (packOf(content) == p && !box.numericalMayBeUninitialized(content))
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
    else
        seedFromBox(packs, variable, box);
}

void RelationalAbstractInterpretation::assumeEdge(const IntraCFGEdge* edge, PackState& packs)
{
    const SVFVar* condition = edge->getCondition();
    if (!condition)
        return;
    const bool taken = edge->getSuccessorCondValue() != 0;
    for (const SVFStmt* definition : condition->getInEdges())
    {
        const auto* cmp = SVFUtil::dyn_cast<CmpStmt>(definition);
        if (!cmp)
            continue;
        const SVFVar* a = cmp->getOpVar(0);
        const SVFVar* b = cmp->getOpVar(1);
        auto p = packOf(a);
        if (!p)
            p = packOf(b);
        if (!p)
            return;
        const auto ea = operand(a, *p), eb = operand(b, *p);
        if (!ea || !eb)
            return;
        std::optional<LinearConstraint> constraint;
        switch (cmp->getPredicate())
        {
        case CmpStmt::ICMP_EQ:
            constraint = taken ? equal(*ea, *eb) : notEqual(*ea, *eb);
            break;
        case CmpStmt::ICMP_NE:
            constraint = taken ? notEqual(*ea, *eb) : equal(*ea, *eb);
            break;
        case CmpStmt::ICMP_SLT:
            constraint = taken ? lessThan(*ea, *eb) : greaterEqual(*ea, *eb);
            break;
        case CmpStmt::ICMP_SLE:
            constraint = taken ? lessEqual(*ea, *eb) : greaterThan(*ea, *eb);
            break;
        case CmpStmt::ICMP_SGT:
            constraint = taken ? greaterThan(*ea, *eb) : lessEqual(*ea, *eb);
            break;
        case CmpStmt::ICMP_SGE:
            constraint = taken ? greaterEqual(*ea, *eb) : lessThan(*ea, *eb);
            break;
        default:
            return; // unsigned and floating comparisons keep the pack unchanged
        }
        packs[*p].assume(*constraint);
        ++assumptions_;
        return;
    }
}

void RelationalAbstractInterpretation::applyEdgePhis(const ICFGEdge* edge, const ICFGNode* target,
        PackState& packs)
{
    const ICFGNode* predecessor = edge->getSrcNode();
    std::map<std::size_t, LinearAssignmentList> relational;
    std::vector<std::pair<Variable, Interval>> unary;
    for (const SVFStmt* stmt : target->getSVFStmts())
    {
        const auto* phi = SVFUtil::dyn_cast<PhiStmt>(stmt);
        if (!phi)
            continue;
        const auto p = packOf(phi->getRes());
        if (!p)
            continue;
        const Variable variable = adapter_.variable(*SVFUtil::cast<ValVar>(phi->getRes()));
        for (u32_t i = 0; i < phi->getOpVarNum(); ++i)
        {
            if (phi->getOpICFGNode(i) != predecessor)
                continue;
            if (const auto value = operand(phi->getOpVar(i), *p))
                relational[*p].push_back({variable, *value});
            else if (const auto* op = SVFUtil::dyn_cast<ValVar>(phi->getOpVar(i)))
                unary.emplace_back(variable, abstractTrace_.count(predecessor) && !op->isPointer()
                                   ? getInterval(op, predecessor) : Interval::top());
            break;
        }
    }
    // Every phi of the block reads the pre-edge values (parallel assignment).
    for (auto& [p, assignments] : relational)
    {
        packs[p].assignParallel(assignments);
        relationalAssignments_ += assignments.size();
    }
    for (const auto& [variable, value] : unary)
    {
        auto& pack = packs[*packOf(variable)];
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
            for (std::size_t p = 0; p < packs_.size(); ++p)
                (*merged)[p] = (*merged)[p].join(source[p]);
    }
    packTrace_.insert_or_assign(node, merged ? std::move(*merged) : topPacks());
    return true;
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
    PackState widened(packs_.size(), OctagonDomain::top());
    for (std::size_t p = 0; p < packs_.size(); ++p)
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
    PackState narrowed(packs_.size(), OctagonDomain::top());
    for (std::size_t p = 0; p < packs_.size(); ++p)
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
    for (const auto& [variable, pack] : owner_)
        if (!adapter_.value(variable))
            seedFromBox(packs, variable, box);
    if (const auto* result = call->getRetICFGNode() ? call->getRetICFGNode()->getActualRet() : nullptr)
        if (const auto p = packOf(result))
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
            for (const auto& [variable, pack] : owner_)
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
