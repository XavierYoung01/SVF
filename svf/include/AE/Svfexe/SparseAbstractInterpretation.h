//===- SparseAbstractInterpretation.h -- Sparse Abstract Execution------//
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

#ifndef SVF_AE_SPARSE_ABSTRACT_INTERPRETATION_H
#define SVF_AE_SPARSE_ABSTRACT_INTERPRETATION_H

#include <atomic>
#include <map>
#include <memory>
#include <optional>
#include <set>

#include "AE/Svfexe/AbstractInterpretation.h"
#include "Graphs/SparseObjGraph.h"

namespace SVF
{

class IndirectSVFGEdge;
class SVFGBuilder;
class VFGNode;

/// Sparse scalar values are stored and read at their defining ICFG nodes.
class SemiSparseAbstractInterpretation : public AbstractInterpretation
{
public:
    using Base = AbstractInterpretation;
    using State = Base::State;
    SemiSparseAbstractInterpretation();

protected:
    const ICFGNode* getICFGNode(const ValVar* var) const;
    SVF::Interval getInterval(const ValVar*, const ICFGNode*) override;
    SVF::Interval getDefinedInterval(const ValVar*, const ICFGNode*) override;
    SVF::AddressSet getAddressSet(const ValVar*, const ICFGNode*) override;
    bool hasAbsValue(const ValVar*, const ICFGNode*) const override;
    bool numericalValueMayBeUninitialized(const ValVar*, const ICFGNode*) const override;
    void updateValue(const ValVar*, const SVF::Interval&, const SVF::AddressSet&, const ICFGNode*) override;
    void addUninitializedNumericalAlternative(const ValVar*, const ICFGNode*) override;
    using Base::getInterval;
    using Base::getAddressSet;
    using Base::hasAbsValue;
    using Base::updateValue;
    void copyAbstractState(const ICFGNode*, const ICFGNode*) override;
    bool mergeStatesFromPredecessors(const ICFGNode*) override;
    std::unique_ptr<SVF::AbstractDomain> cloneCycleHeadState(const ICFGCycleWTO*) override;
    bool widenCycleState(const SVF::AbstractDomain&, const SVF::AbstractDomain&, const ICFGCycleWTO*) override;
    bool narrowCycleState(const SVF::AbstractDomain&, const SVF::AbstractDomain&, const ICFGCycleWTO*) override;
    virtual State propagatedState(const State& state) const;
    std::set<SVF::Variable> scalarVariables(const State& state) const;
    void forgetScalarValues(State& state) const;
    void updateFlowState(const ICFGNode*, State state);
    void collectComponentScalarInputs(const ICFGNode*, State&) override;
    void scatterCycleValues(const State&, const ICFGNode*);

    // ---- Control table (DESIGN.md §7 P2, -ae-control-table) -----------
    // In full-sparse mode a merge keeps only a predecessor's control facts:
    // whether it has a state, whether that state is bottom, and its
    // lifetimes (FullSparseAbstractInterpretation::propagatedState). These
    // facts live in their own journaled table, derived from the trace.
    struct ControlFacts
    {
        bool bottom = false;
        SVF::LifetimeDomain lifetimes = SVF::LifetimeDomain::bottom(); ///< unused when bottom
    };
    struct ControlEqual
    {
        bool operator()(const ControlFacts& left, const ControlFacts& right) const
        {
            return left.bottom == right.bottom &&
                   (left.bottom || left.lifetimes.isIdenticalTo(right.lifetimes));
        }
        static std::size_t retentionCost(const ControlFacts&)
        {
            return sizeof(ControlFacts) + 64;
        }
    };
    /// What a conditional in-edge contributes to its target's merge: nothing
    /// when infeasible, else the control facts of the refined incoming state.
    struct EdgeFlow
    {
        bool feasible = false;
        ControlFacts facts;
    };
    struct EdgeFlowEqual
    {
        bool operator()(const EdgeFlow& left, const EdgeFlow& right) const
        {
            return left.feasible == right.feasible &&
                   (!left.feasible || ControlEqual{}(left.facts, right.facts));
        }
        static std::size_t retentionCost(const EdgeFlow&)
        {
            return sizeof(EdgeFlow) + 64;
        }
    };
    bool controlFactsOnly() const override
    {
        return controlOn_;
    }
    void syncControl() override;
    void controlStep(const ICFGNode* node) override;
    void reportControl(const char* label) override;
    static ControlFacts factsOf(const State& state);
    /// The state a merge joins for these facts (as propagatedState does).
    State factsState(const ControlFacts& facts) const;
    /// The node's control facts; none when it has no state.
    std::optional<ControlFacts> controlOf(const ICFGNode* node) const;
    /// v2.2's feasibility test and refinement of a conditional edge, on the
    /// predecessor's whole state.
    EdgeFlow computeEdgeFlow(const IntraCFGEdge* edge, const ICFGNode* predecessor);
    /// The base predecessor loop over control facts.
    bool mergeFromControl(const ICFGNode* node);
    /// Whole-trace resets drop the derived tables too.
    void clearControl();

    bool controlOn_ = false;
    summary::JournaledMap<Map<const ICFGNode*, ControlFacts>, ControlEqual> control_{"control", 58};
    summary::JournaledMap<Map<const ICFGEdge*, EdgeFlow>, EdgeFlowEqual> edgeFlow_{"edge-flow", 57};
    std::atomic<std::uint64_t> controlSteps_{0};
    std::atomic<std::uint64_t> edgeFlowMissing_{0};
    std::atomic<std::uint64_t> controlInconsistent_{0};
};

class FullSparseAbstractInterpretation : public SemiSparseAbstractInterpretation
{
public:
    using Base = SemiSparseAbstractInterpretation;
    using State = typename Base::State;
    FullSparseAbstractInterpretation();
    ~FullSparseAbstractInterpretation() override;
public:
    void addNodeReadHints(const ICFGNode* node, std::vector<std::uint32_t>& reads) override;

protected:
    bool mergeStatesFromPredecessors(const ICFGNode* node) override;
    std::optional<ComponentInput> probeComponentInput(const ICFGNode*) override;
    void installComponentInput(const ICFGNode*, ComponentInput) override;
    State propagatedState(const State& source) const override;
    void storeValue(const ValVar* pointer, const Interval& interval,
                    const AddressSet& addresses, const ICFGNode* node,
                    const SVFType* accessType = nullptr, u64_t alignment = 0) override;
    void recordMemoryDefinition(const ObjVar& object, const ICFGNode* node) override;
    /// Memory-definition support per node (integrated reuse moves it aside).
    using MemorySupport = summary::JournaledMap<Map<const ICFGNode*, NodeBS>>;
    MemorySupport& memorySupport()
    {
        return memoryDefinitionSupport_;
    }

private:
    std::unique_ptr<SparseObjGraph> objRoutes_;
    MemorySupport memoryDefinitionSupport_{"memory-support", 30};
};

} // namespace SVF

#endif // SVF_AE_SPARSE_ABSTRACT_INTERPRETATION_H
