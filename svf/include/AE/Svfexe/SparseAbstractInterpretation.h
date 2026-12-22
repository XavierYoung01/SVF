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

#include <mutex>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <utility>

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
    void preNodeSets(const ICFGNode* node, NodeBS& reads, NodeBS& writes) override;
    void preEntrySiteReads(const ICFGNode* entry, const ICFGNode* site, NodeBS& reads) override;
    bool mergeStatesFromPredecessors(const ICFGNode*) override;
    bool depSameFacets(const State& before, const State& after) const override;
    enum class BranchMemory { Infeasible, Refined, Unrefined };
    BranchMemory refineBranchMemory(const IntraCFGEdge*, const State&, std::optional<State>&);
    std::unique_ptr<SVF::AbstractDomain> cloneCycleHeadState(const ICFGCycleWTO*) override;
    bool widenCycleState(const SVF::AbstractDomain&, const SVF::AbstractDomain&, const ICFGCycleWTO*) override;
    bool narrowCycleState(const SVF::AbstractDomain&, const SVF::AbstractDomain&, const ICFGCycleWTO*) override;
    virtual State propagatedState(const State& state) const;
    /// D-072 dual check: what the facet chain carries out of a source (its shadow, else its propagated facets).
    virtual State chainOf(const State& source) const
    {
        return propagatedState(source);
    }
    /// -ae-dep-order: a reached node's starting state (memory Top base, no facets).
    virtual State depBaseState() const
    {
        return topState();
    }
    std::set<SVF::Variable> scalarVariables(const State& state) const;
    void forgetScalarValues(State& state) const;
    void updateFlowState(const ICFGNode*, State state);
    void collectComponentScalarInputs(const ICFGNode*, State&, const ICFGNode* readAt = nullptr) override;
    void scatterCycleValues(const State&, const ICFGNode*);
    bool preSelfDependent(const ICFGNode* node) const override;
    int preReadKind(const ICFGNode* node, const ICFGNode* source) const override;
    void d074Refresh() override;
    const ICFGNode* d074DefSite(const ValVar* var) const override
    {
        return getICFGNode(var);
    }
    /// AE_READ_CHECK: report a read of var that the node's NodeScalarReads
    /// list (the memo key's source) lacks.
    void readCheck(const ValVar* var, const ICFGNode* reader) const;
    /// The hosted argv allocation's argc while the hosted argv model is on.
    const SVFVar* hostedArgvArgc() const;
    /// Branch edges a memory route into node starts from or passes (sparse routes).
    virtual void routeBranchEdges(const ICFGNode*, std::vector<const IntraCFGEdge*>&) const {}
    /// The hooks NodeScalarReads.h's forEachScalarRead takes.
    struct ReadHooks
    {
        const SemiSparseAbstractInterpretation& ai;
        const SVFVar* nullCompared(const CmpStmt& cmp) const { return nullComparisonOperand(cmp); }
        const SVFVar* hostedArgc() const { return ai.hostedArgvArgc(); }
        template <typename Fn> void forEachRouteBranchEdge(const ICFGNode* node, Fn&& fn) const
        {
            std::vector<const IntraCFGEdge*> edges;
            ai.routeBranchEdges(node, edges);
            for (const IntraCFGEdge* edge : edges)
                fn(edge);
        }
    };
    ReadHooks readHooks() const { return ReadHooks{*this}; }

private:
    Map<const ValVar*, std::vector<std::pair<const SVFBasicBlock*, bool>>> nullGuards_;
    /// Cycle heads keep their cycle's scalars (the widening snapshot); updateFlowState preserves them.
    Map<const ICFGNode*, std::vector<const ValVar*>> cycleHeadValVars_;
    std::once_flag cycleHeadOnce_;
    const std::vector<const ValVar*>* cycleHeadValVars(const ICFGNode* node);
    void fillCycleHeadValVars();
};

class FullSparseAbstractInterpretation : public SemiSparseAbstractInterpretation
{
public:
    using Base = SemiSparseAbstractInterpretation;
    using State = typename Base::State;
    FullSparseAbstractInterpretation();
    ~FullSparseAbstractInterpretation() override;
protected:
    bool mergeStatesFromPredecessors(const ICFGNode* node) override;
    /// AE_FACET_REUSE (Boss #7720): reuse a node's last facet-step result when its inputs are the same objects.
    static bool facetReuseOn();
    /// -ae-sparse-routes (J1): whether a route leaving the passed edge's
    /// branch on that edge would count, by the merge's own branch test.
    bool isArmLive(const IntraCFGEdge* passed);
    std::optional<ComponentInput> probeComponentInput(const ICFGNode*, bool exact) override;
    void installComponentInput(const ICFGNode*, ComponentInput) override;
    bool entryOutputSame(const ICFGNode* entry) override;
    void collectComponentRouteInputs(const ICFGNode*, const Set<const ICFGNode*>&,
                                     ComponentRoutes&) override;
    State propagatedState(const State& source) const override;
    /// v1.10's propagated facets (Top memory base with lifetimes, allocation sizes and walk markers).
    State facetState(const State& source) const;
    State chainOf(const State& source) const override;
    bool depEdgeLive(const IntraCFGEdge* edge) override
    {
        return isArmLive(edge);
    }
    void storeValue(const ValVar* pointer, const Interval& interval,
                    const AddressSet& addresses, const ICFGNode* node,
                    const SVFType* accessType = nullptr, u64_t alignment = 0) override;
    void recordMemoryDefinition(const ObjVar& object, const ICFGNode* node) override;
    void preNodeSets(const ICFGNode* node, NodeBS& reads, NodeBS& writes) override;
    void preEntrySiteReads(const ICFGNode* entry, const ICFGNode* site, NodeBS& reads) override;
    void routeBranchEdges(const ICFGNode* node, std::vector<const IntraCFGEdge*>& edges) const override;
    bool preSelfDependent(const ICFGNode* node) const override;
    int preReadKind(const ICFGNode* node, const ICFGNode* source) const override;
    void preReserve(std::size_t slots) override
    {
        Base::preReserve(slots);
        memoryDefinitionSupport_.reserveNodes(slots);
    }
    void preDigestNode(const ICFGNode* node, std::vector<std::string>& lines) const override;
    void ovlEnableTables() override;
    void actTake(const ICFGNode* node, ActTables& out) override;
    void actPeekSupport(const ICFGNode* node, ActTables& out) const override;
    void actDropSupport(const ICFGNode* node) override;
    void actPut(const ICFGNode* node, ActTables& in) override;
    std::optional<NodeBS> actCheckSupport(const ICFGNode* node) const override
    {
        const auto found = std::as_const(memoryDefinitionSupport_).find(node);
        if (found == memoryDefinitionSupport_.end())
            return std::nullopt;
        return found->second;
    }
    bool lacksMemoryRoute(const ObjVar&, const ICFGNode*, const State&) const override;
    /// Memory-definition support per node (integrated reuse moves it aside).
    using MemorySupport = summary::JournaledMap<NodeSlotMap<ICFGNode, NodeBS>>;
    MemorySupport& memorySupport()
    {
        return memoryDefinitionSupport_;
    }

private:
    std::unique_ptr<SparseObjGraph> objRoutes_;
    /// -ae-dep-order item 3 (D-072, Logan #6525): lifetime and allocation-size routes, separate from contents.
    std::unique_ptr<SparseObjGraph> metaRoutes_;
    MemorySupport memoryDefinitionSupport_{"memory-support", 30};
    /// The call rule's entry snapshots of the memory support (entryOutputSame).
    Map<const ICFGNode*, std::optional<NodeBS>> entrySupport_;
    /// Owner of the per-thread field-coordinate cache in the sparse merge: a
    /// serial number, so an analysis built at a freed one's address does not
    /// inherit its cache (Reviewer #3469).
    static std::uint64_t newCoordinateSerial();
    std::uint64_t coordinateSerial_ = newCoordinateSerial();
};

} // namespace SVF

#endif // SVF_AE_SPARSE_ABSTRACT_INTERPRETATION_H
