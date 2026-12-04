//===- PackRules.h -- Relational transfer rules shared by the overlays ----===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// Pack membership and the relational form of statements, branch conditions
// and edge phi assignments (T-107). The dense and the full-sparse overlay use
// the same rules, so their results differ only through the execution mode.
#ifndef SVF_AE_PACK_RULES_H
#define SVF_AE_PACK_RULES_H

#include "AE/Core/NumericalDomain.h"
#include "AE/Core/RelationPacking.h"
#include <map>
#include <optional>
#include <vector>

namespace SVF
{
class ICFGEdge;
class ICFGNode;
class IntraCFGEdge;
class SVFStmt;
class SVFVar;
class SVFIRAdapter;

class PackRules
{
public:
    explicit PackRules(const SVFIRAdapter& adapter) : adapter_(adapter) {}
    void setPacks(RelationPacking packs);
    const RelationPacking& packs() const
    {
        return packs_;
    }
    const std::map<Variable, std::size_t>& owners() const
    {
        return owner_;
    }
    std::optional<std::size_t> packOf(Variable variable) const;
    std::optional<std::size_t> packOf(const SVFVar* value) const;
    /// Integer constant, or a member of the given pack.
    std::optional<LinearExpression> operand(const SVFVar* value, std::size_t pack) const;
    /// Relational right-hand side of a statement that defines a member of pack.
    std::optional<LinearExpression> expression(const SVFStmt* stmt, std::size_t pack) const;
    /// Pack and constraint a conditional edge assumes, if relational.
    std::optional<std::pair<std::size_t, LinearConstraint>> branch(const IntraCFGEdge* edge) const;
    /// Phi assignments of target's block executed on edge (one list per pack),
    /// and phi targets whose operand is not relational on that edge.
    struct EdgePhis
    {
        std::map<std::size_t, LinearAssignmentList> relational;
        std::vector<std::pair<Variable, const SVFVar*>> unary;
    };
    EdgePhis edgePhis(const ICFGEdge* edge, const ICFGNode* target) const;

private:
    const SVFIRAdapter& adapter_;
    RelationPacking packs_;
    std::map<Variable, std::size_t> owner_;
};
}
#endif
