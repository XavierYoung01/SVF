//===- RelationalAbstractInterpretation.h -- Packed Octagon overlay -------===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// Packed Octagon analysis on the native interpreter (D-043, T-107). The native
// interpreter keeps computing the Box/Address state exactly as in Box mode;
// this overlay adds one Octagon per DUET pack and reduces pack bounds into
// the Box values of pack members. Statements that the overlay cannot express
// relationally give their pack member the Box interval computed natively.
//
// This class is the dense reference: one pack state per ICFG node.
#ifndef SVF_AE_RELATIONAL_ABSTRACT_INTERPRETATION_H
#define SVF_AE_RELATIONAL_ABSTRACT_INTERPRETATION_H

#include "AE/Core/OctagonDomain.h"
#include "AE/Core/RelationPacking.h"
#include "AE/Svfexe/PackRules.h"
#include "AE/Svfexe/AbstractInterpretation.h"

#include <map>
#include <memory>
#include <optional>
#include <vector>

namespace SVF
{
class RelationalAbstractInterpretation : public AbstractInterpretation
{
public:
    using Base = AbstractInterpretation;
    RelationalAbstractInterpretation();
    void runOnModule() override;

    /// Read-side reduction: a pack member reads its native Box value
    /// intersected with the bound of its pack at the node. The Box state
    /// itself stays exactly the native one.
    SVF::Interval getInterval(const ValVar* var, const ICFGNode* node) override;
    SVF::Interval getInterval(const ObjVar* var, const ICFGNode* node) override;
    using Base::getInterval;

protected:
    void handleSVFStatement(const SVFStmt* stmt) override;
    bool mergeStatesFromPredecessors(const ICFGNode* node) override;
    std::unique_ptr<SVF::AbstractDomain> cloneCycleHeadState(const ICFGCycleWTO* cycle) override;
    bool widenCycleState(const SVF::AbstractDomain& previous, const SVF::AbstractDomain& current,
                         const ICFGCycleWTO* cycle) override;
    bool narrowCycleState(const SVF::AbstractDomain& previous, const SVF::AbstractDomain& current,
                          const ICFGCycleWTO* cycle) override;
    void handleExtCall(const CallICFGNode* call) override;
    void skipRecursionWithTop(const CallICFGNode* call) override;
    void resetAbstractState(const ICFGNode* node) override;
    void copyAbstractState(const ICFGNode* source, const ICFGNode* destination) override;
    /// Component memoization (native) must also see the pack input, and its
    /// probe must not leave the node's pack state changed.
    std::optional<ComponentInput> probeComponentInput(const ICFGNode* node, bool exact) override;
    /// The call rule also compares the entry's pack state; no direct probe.
    bool entryOutputSame(const ICFGNode* entry) override;
    bool memoEntryProbeSafe() const override
    {
        return false;
    }

private:
    using PackState = std::vector<OctagonDomain>;

    std::string describeMemoVariable(SVF::Variable variable) const override;
    const char* memoCheckArm() const override
    {
        return "relational-dense";
    }
    PackRules rules_;
    std::map<const ICFGNode*, PackState> packTrace_;
    std::map<const SVF::AbstractDomain*, PackState> cycleSnapshots_;
    /// Pack input of a component head at its last executed visit.
    std::map<const ICFGNode*, PackState> componentPackInputs_;
    std::map<const ICFGNode*, std::optional<PackState>> entryPacks_;
    std::size_t relationalAssignments_ = 0, intervalAssignments_ = 0, assumptions_ = 0;

    void computePacks();
    PackState topPacks() const;
    PackState& packsAt(const ICFGNode* node);
    /// Give a pack member the Box value computed natively at the node.
    void seedFromBox(PackState& packs, Variable variable, const State& box);
    SVF::Interval reduced(Variable variable, SVF::Interval native, const ICFGNode* node) const;
    void assumeEdge(const IntraCFGEdge* edge, PackState& packs);
    void applyEdgePhis(const ICFGEdge* edge, const ICFGNode* target, PackState& packs);
    bool equalPacks(const PackState& left, const PackState& right) const;
};
}
#endif
