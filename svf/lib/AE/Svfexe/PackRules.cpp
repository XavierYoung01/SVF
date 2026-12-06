//===- PackRules.cpp -- Relational transfer rules shared by the overlays --===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/PackRules.h"
#include "AE/Svfexe/PublishedPacking.h"
#include <algorithm>
#include "AE/Svfexe/SVFIRAdapter.h"
#include "Graphs/ICFG.h"
#include "SVFValues/SVFStatements.h"
#include "SVFValues/SVFVariables.h"
#include "Util/SVFUtil.h"

using namespace SVF;

namespace
{
bool isBoolean(const SVFVar* value)
{
    const auto* type = value->getType() ? SVFUtil::dyn_cast<SVFIntegerType>(value->getType()) : nullptr;
    return type && type->getBitWidth() == 1;
}
}

void PackRules::setPacks(RelationPacking packs)
{
    packs_ = std::move(packs);
    owner_.clear();
    for (std::size_t p = 0; p < packs_.size(); ++p)
        for (Variable v : packs_[p])
            owner_[v].push_back(p);
}

std::optional<std::size_t> PackRules::packOf(Variable variable) const
{
    const auto& packs = packsOf(variable);
    return packs.empty() ? std::nullopt : std::optional<std::size_t>(packs.front());
}

std::optional<std::size_t> PackRules::packOf(const SVFVar* value) const
{
    const auto* v = value ? SVFUtil::dyn_cast<ValVar>(value) : nullptr;
    if (!v || v->isPointer() || !adapter_.contains(*v))
        return std::nullopt;
    return packOf(adapter_.variable(*v));
}

const std::vector<std::size_t>& PackRules::packsOf(Variable variable) const
{
    static const std::vector<std::size_t> empty;
    const auto members = owner_.find(variable);
    return members == owner_.end() ? empty : members->second;
}

const std::vector<std::size_t>& PackRules::packsOf(const SVFVar* value) const
{
    static const std::vector<std::size_t> empty;
    const auto* v = value ? SVFUtil::dyn_cast<ValVar>(value) : nullptr;
    if (!v || v->isPointer() || !adapter_.contains(*v))
        return empty;
    return packsOf(adapter_.variable(*v));
}

bool PackRules::contains(Variable variable, std::size_t pack) const
{
    const auto& packs = packsOf(variable);
    return std::binary_search(packs.begin(), packs.end(), pack);
}

std::optional<LinearExpression> PackRules::storeExpression(const SVFStmt* stmt, Variable target,
        std::size_t pack) const
{
    if (source_)
    {
        const auto found = source_->writes.find(stmt->getICFGNode());
        if (found != source_->writes.end())
            for (const auto& assignment : found->second)
                if (assignment.modified.count(target) && assignment.expression &&
                        std::all_of(assignment.expression->terms().begin(), assignment.expression->terms().end(),
                                    [&](const auto& term)
            {
                return contains(term.first, pack);
                }))
        return assignment.expression;
    }
    return operand(SVFUtil::cast<StoreStmt>(stmt)->getRHSVar(), pack);
}

PackRules::Assumptions PackRules::assumptions(const std::vector<LinearExpression>& bounds) const
{
    Assumptions result;
    const LinearExpression zero(Rational(0));
    for (const auto& bound : bounds)
        if (!bound.terms().empty())
            for (const auto pack : packsOf(bound.terms().begin()->first))
                if (std::all_of(bound.terms().begin(), bound.terms().end(),
                                [&](const auto& term)
            {
                return contains(term.first, pack);
                }))
    result.emplace(pack, lessEqual(bound, zero));
    return result;
}

PackRules::Assumptions PackRules::nodeAssumptions(const ICFGNode* node) const
{
    if (source_)
    {
        const auto found = source_->nodeGuards.find(node);
        if (found != source_->nodeGuards.end())
            return assumptions(found->second.bounds);
    }
    return {};
}

std::optional<LinearExpression> PackRules::operand(const SVFVar* value, std::size_t pack) const
{
    if (const auto* constant = value ? SVFUtil::dyn_cast<ConstIntValVar>(value) : nullptr)
        return LinearExpression(SVFIRAdapter::integerConstant(*constant));
    const auto* v = value ? SVFUtil::dyn_cast<ValVar>(value) : nullptr;
    if (!v || v->isPointer() || !adapter_.contains(*v))
        return std::nullopt;
    const auto variable = adapter_.variable(*v);
    return contains(variable, pack) ? std::optional<LinearExpression>(variable) : std::nullopt;
}

std::optional<LinearExpression> PackRules::expression(const SVFStmt* stmt, std::size_t pack) const
{
    if (const auto* copy = SVFUtil::dyn_cast<CopyStmt>(stmt))
    {
        if (copy->getCopyKind() == CopyStmt::COPYVAL)
            return operand(copy->getRHSVar(), pack);
        // Sign extension preserves signed integers. The Boolean encoding
        // can hold 1 for true, which sign extends to -1 in LLVM.
        if (copy->isSext() && !isBoolean(copy->getRHSVar()))
            return operand(copy->getRHSVar(), pack);
        return std::nullopt;
    }
    if (const auto* binary = SVFUtil::dyn_cast<BinaryOPStmt>(stmt))
    {
        // Unsigned no-wrap alone does not preserve the signed difference.
        if (!binary->hasNoSignedWrap() || isBoolean(binary->getRes()))
            return std::nullopt;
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

namespace
{
const SVFStmt* uniqueDefinition(const SVFVar* value)
{
    return value->getInEdges().size() == 1 ? *value->getInEdges().begin() : nullptr;
}

// Trace only encodings that determine the truth of a single comparison.
const CmpStmt* branchComparison(const SVFVar* condition, bool& taken)
{
    while (isBoolean(condition))
    {
        const auto* definition = uniqueDefinition(condition);
        if (!definition)
            break;
        if (const auto* cmp = SVFUtil::dyn_cast<CmpStmt>(definition))
        {
            const auto predicate = cmp->getPredicate();
            if (predicate == CmpStmt::ICMP_EQ || predicate == CmpStmt::ICMP_NE)
            {
                const SVFVar* boolean = nullptr;
                for (unsigned i = 0; i < 2; ++i)
                {
                    const auto* zero = SVFUtil::dyn_cast<ConstIntValVar>(cmp->getOpVar(i));
                    if (!zero || SVFIRAdapter::integerConstant(*zero) != Rational(0))
                        continue;
                    const auto* other = cmp->getOpVar(1 - i);
                    const auto* otherDef = uniqueDefinition(other);
                    const auto* copy = otherDef ? SVFUtil::dyn_cast<CopyStmt>(otherDef) : nullptr;
                    if (copy && copy->isZext() && isBoolean(copy->getRHSVar()))
                        boolean = copy->getRHSVar();
                }
                if (boolean)
                {
                    condition = boolean;
                    taken = taken == (predicate == CmpStmt::ICMP_NE);
                    continue;
                }
            }
            return cmp;
        }

        const auto* binary = SVFUtil::dyn_cast<BinaryOPStmt>(definition);
        if (!binary || binary->getOpcode() != BinaryOPStmt::Xor)
            break;
        const SVFVar* operand = nullptr;
        for (unsigned i = 0; i < 2; ++i)
        {
            const auto* bit = SVFUtil::dyn_cast<ConstIntValVar>(binary->getOpVar(i));
            if (bit && bit->getIntegerLiteral().bitWidth == 1)
            {
                operand = binary->getOpVar(1 - i);
                taken ^= bit->getZExtValue() == 1;
                break;
            }
        }
        if (!operand)
            break;
        condition = operand;
    }
    return nullptr;
}
}

PackRules::Assumptions PackRules::branch(const IntraCFGEdge* edge, bool normalizeBoolean) const
{
    Assumptions result;
    if (source_)
    {
        const auto found = source_->edgeGuards.find(edge);
        if (found != source_->edgeGuards.end())
            result = assumptions(found->second.bounds);
    }
    const SVFVar* condition = edge ? edge->getCondition() : nullptr;
    if (!condition)
        return result;
    bool taken = edge->getSuccessorCondValue() != 0;
    const CmpStmt* normalized = nullptr;
    if (normalizeBoolean)
    {
        const auto& statements = edge->getSrcNode()->getSVFStmts();
        const auto* branch = statements.empty() ? nullptr : SVFUtil::dyn_cast<BranchStmt>(statements.back());
        if (!branch || branch->getNumSuccessors() != 2 ||
                branch->getSuccessorCondValue(0) != 1 || branch->getSuccessorCondValue(1) != 0)
            return result;
        normalized = branchComparison(condition, taken);
        if (!normalized)
            return result;
    }
    const auto addComparison = [&](const CmpStmt* cmp)
    {
        const SVFVar* a = cmp->getOpVar(0);
        const SVFVar* b = cmp->getOpVar(1);
        // The Box encoding of i1 uses 0/1, which disagrees with signed
        // ordering of LLVM i1. Wrapped Boolean tests are handled above.
        if (normalizeBoolean && (isBoolean(a) || isBoolean(b)))
            return;
        const auto& first = packsOf(a);
        const auto& candidates = first.empty() ? packsOf(b) : first;
        for (const auto pack : candidates)
        {
            if (result.count(pack))
                continue;
            const auto ea = operand(a, pack), eb = operand(b, pack);
            if (!ea || !eb)
                continue;
            switch (cmp->getPredicate())
            {
            case CmpStmt::ICMP_EQ:
                result.emplace(pack, taken ? equal(*ea, *eb) : notEqual(*ea, *eb));
                break;
            case CmpStmt::ICMP_NE:
                result.emplace(pack, taken ? notEqual(*ea, *eb) : equal(*ea, *eb));
                break;
            case CmpStmt::ICMP_SLT:
                result.emplace(pack, taken ? lessThan(*ea, *eb) : greaterEqual(*ea, *eb));
                break;
            case CmpStmt::ICMP_SLE:
                result.emplace(pack, taken ? lessEqual(*ea, *eb) : greaterThan(*ea, *eb));
                break;
            case CmpStmt::ICMP_SGT:
                result.emplace(pack, taken ? greaterThan(*ea, *eb) : lessEqual(*ea, *eb));
                break;
            case CmpStmt::ICMP_SGE:
                result.emplace(pack, taken ? greaterEqual(*ea, *eb) : lessThan(*ea, *eb));
                break;
            default:
                break; // unsigned and floating comparisons
            }
        }
    };
    if (normalized)
        addComparison(normalized);
    else
        for (const SVFStmt* definition : condition->getInEdges())
            if (const auto* cmp = SVFUtil::dyn_cast<CmpStmt>(definition))
            {
                addComparison(cmp);
                break;
            }
    return result;
}

PackRules::EdgePhis PackRules::edgePhis(const ICFGEdge* edge, const ICFGNode* target) const
{
    EdgePhis result;
    const ICFGNode* predecessor = edge->getSrcNode();
    // The ICFG has one node per instruction, so the phis of one block sit on
    // a chain of nodes; only the first receives the CFG edge. All of them
    // read the pre-edge values, so they form one parallel assignment here.
    std::vector<const SVFStmt*> stmts;
    for (const ICFGNode* node = target; node;)
    {
        bool anyPhi = false;
        for (const SVFStmt* stmt : node->getSVFStmts())
        {
            stmts.push_back(stmt);
            anyPhi |= SVFUtil::isa<PhiStmt>(stmt);
        }
        if (!anyPhi || node->getOutEdges().size() != 1)
            break;
        const ICFGNode* next = (*node->getOutEdges().begin())->getDstNode();
        const auto* intra = SVFUtil::dyn_cast<IntraCFGEdge>(*node->getOutEdges().begin());
        if (!intra || intra->getCondition() || next->getFun() != node->getFun() || next->getInEdges().size() != 1)
            break;
        bool nextPhi = false;
        for (const SVFStmt* stmt : next->getSVFStmts())
            nextPhi |= SVFUtil::isa<PhiStmt>(stmt);
        node = nextPhi ? next : nullptr;
    }
    for (const SVFStmt* stmt : stmts)
    {
        const auto* phi = SVFUtil::dyn_cast<PhiStmt>(stmt);
        if (!phi)
            continue;
        const auto& packs = packsOf(phi->getRes());
        if (packs.empty())
            continue;
        const Variable variable = adapter_.variable(*SVFUtil::cast<ValVar>(phi->getRes()));
        for (u32_t i = 0; i < phi->getOpVarNum(); ++i)
        {
            if (phi->getOpICFGNode(i) != predecessor)
                continue;
            for (const auto pack : packs)
                if (const auto value = operand(phi->getOpVar(i), pack))
                    result.relational[pack].push_back({variable, *value});
                else
                    result.unary[pack].emplace_back(variable, phi->getOpVar(i));
            break;
        }
    }
    return result;
}
