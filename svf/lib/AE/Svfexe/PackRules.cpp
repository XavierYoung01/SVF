//===- PackRules.cpp -- Relational transfer rules shared by the overlays --===//
// SPDX-License-Identifier: AGPL-3.0-or-later
#include "AE/Svfexe/PackRules.h"
#include "AE/Svfexe/SVFIRAdapter.h"
#include "Graphs/ICFG.h"
#include "SVFValues/SVFStatements.h"
#include "SVFValues/SVFVariables.h"
#include "Util/SVFUtil.h"

using namespace SVF;

void PackRules::setPacks(RelationPacking packs)
{
    packs_ = std::move(packs);
    owner_.clear();
    for (std::size_t p = 0; p < packs_.size(); ++p)
        for (Variable v : packs_[p])
            owner_.emplace(v, p);
}

std::optional<std::size_t> PackRules::packOf(Variable variable) const
{
    const auto it = owner_.find(variable);
    if (it == owner_.end())
        return std::nullopt;
    return it->second;
}

std::optional<std::size_t> PackRules::packOf(const SVFVar* value) const
{
    const auto* v = value ? SVFUtil::dyn_cast<ValVar>(value) : nullptr;
    if (!v || v->isPointer() || !adapter_.contains(*v))
        return std::nullopt;
    return packOf(adapter_.variable(*v));
}

std::optional<LinearExpression> PackRules::operand(const SVFVar* value, std::size_t pack) const
{
    if (const auto* constant = value ? SVFUtil::dyn_cast<ConstIntValVar>(value) : nullptr)
        return LinearExpression(SVFIRAdapter::integerConstant(*constant));
    const auto p = packOf(value);
    if (!p || *p != pack)
        return std::nullopt;
    return LinearExpression(adapter_.variable(*SVFUtil::cast<ValVar>(value)));
}

std::optional<LinearExpression> PackRules::expression(const SVFStmt* stmt, std::size_t pack) const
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

std::optional<std::pair<std::size_t, LinearConstraint>> PackRules::branch(const IntraCFGEdge* edge) const
{
    const SVFVar* condition = edge ? edge->getCondition() : nullptr;
    if (!condition)
        return std::nullopt;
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
            return std::nullopt;
        const auto ea = operand(a, *p), eb = operand(b, *p);
        if (!ea || !eb)
            return std::nullopt;
        switch (cmp->getPredicate())
        {
        case CmpStmt::ICMP_EQ:
            return std::make_pair(*p, taken ? equal(*ea, *eb) : notEqual(*ea, *eb));
        case CmpStmt::ICMP_NE:
            return std::make_pair(*p, taken ? notEqual(*ea, *eb) : equal(*ea, *eb));
        case CmpStmt::ICMP_SLT:
            return std::make_pair(*p, taken ? lessThan(*ea, *eb) : greaterEqual(*ea, *eb));
        case CmpStmt::ICMP_SLE:
            return std::make_pair(*p, taken ? lessEqual(*ea, *eb) : greaterThan(*ea, *eb));
        case CmpStmt::ICMP_SGT:
            return std::make_pair(*p, taken ? greaterThan(*ea, *eb) : lessEqual(*ea, *eb));
        case CmpStmt::ICMP_SGE:
            return std::make_pair(*p, taken ? greaterEqual(*ea, *eb) : lessThan(*ea, *eb));
        default:
            return std::nullopt; // unsigned and floating comparisons
        }
    }
    return std::nullopt;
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
        const auto p = packOf(phi->getRes());
        if (!p)
            continue;
        const Variable variable = adapter_.variable(*SVFUtil::cast<ValVar>(phi->getRes()));
        for (u32_t i = 0; i < phi->getOpVarNum(); ++i)
        {
            if (phi->getOpICFGNode(i) != predecessor)
                continue;
            if (const auto value = operand(phi->getOpVar(i), *p))
                result.relational[*p].push_back({variable, *value});
            else
                result.unary.emplace_back(variable, phi->getOpVar(i));
            break;
        }
    }
    return result;
}
