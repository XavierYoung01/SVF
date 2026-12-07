//===- FullSparseRelationalAbstractInterpretation.h -- Sparse packed Octagon ===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// Full-sparse packed Octagon analysis (D-043, T-107 N5). The native
// FullSparseAbstractInterpretation computes the Box/Address facts (semi-sparse
// top-level values, memory along SVFG object routes). Octagon packs live in
// pack SSA: one value per version, defined at statements, branch and phi
// edges, merges, cycle heads and non-intra nodes. Pack members are reduced on
// read, as in the dense overlay, and the relational transfers are the shared
// PackRules, so dense and sparse relational runs differ only through the
// execution mode.
#ifndef SVF_AE_FULL_SPARSE_RELATIONAL_ABSTRACT_INTERPRETATION_H
#define SVF_AE_FULL_SPARSE_RELATIONAL_ABSTRACT_INTERPRETATION_H

#include "AE/Core/OctagonDomain.h"
#include "AE/Svfexe/PackRules.h"
#include "AE/Svfexe/PackSSA.h"
#include "AE/Svfexe/SparseAbstractInterpretation.h"

#include <atomic>
#include <map>
#include <mutex>
#include <optional>
#include <memory>
#include <functional>
#include <set>
#include <string>
#include <tuple>
#include <vector>

namespace SVF
{
class FullSparseRelationalAbstractInterpretation : public FullSparseAbstractInterpretation
{
public:
    bool relationalOffsetBelowSize(const GepStmt* gep, const AddrStmt* address, const ICFGNode* node) override;
    using Base = FullSparseAbstractInterpretation;
    FullSparseRelationalAbstractInterpretation();
    void runOnModule() override;
    SVF::Interval getInterval(const ValVar* var, const ICFGNode* node) override;
    SVF::Interval getInterval(const ObjVar* var, const ICFGNode* node) override;
    using Base::getInterval;

protected:
    void handleSVFStatement(const SVFStmt* stmt) override;
    bool mergeStatesFromPredecessors(const ICFGNode* node) override;
    bool isBranchEdgeFeasibleAt(const IntraCFGEdge* edge, const ICFGNode* predecessor) override;
    std::unique_ptr<SVF::AbstractDomain> cloneCycleHeadState(const ICFGCycleWTO* cycle) override;
    bool widenCycleState(const SVF::AbstractDomain& previous, const SVF::AbstractDomain& current,
                         const ICFGCycleWTO* cycle) override;
    bool narrowCycleState(const SVF::AbstractDomain& previous, const SVF::AbstractDomain& current,
                          const ICFGCycleWTO* cycle) override;
    void handleExtCall(const CallICFGNode* call) override;
    /// Component memoization (native) must also see the pack inputs, and its
    /// probe must not leave pack versions changed.
    std::optional<ComponentInput> probeComponentInput(const ICFGNode* node) override;
    void installComponentInput(const ICFGNode* node, ComponentInput input) override;
    void skipRecursionWithTop(const CallICFGNode* call) override;

private:
    using Values = std::map<PackSSA::VersionID, OctagonDomain>;
    struct OctagonEqual
    {
        /// Equivalent packs can differ in representation, which widening sees.
        static constexpr bool parSameVersion = true;
        bool operator()(const OctagonDomain& left, const OctagonDomain& right) const
        {
            return left.isEquivalentTo(right) == CheckResult::True;
        }
        static std::size_t retentionCost(const OctagonDomain& value)
        {
            return sizeof(value) + 128 + value.allocatedBoundSlots() * sizeof(Bound);
        }
    };
    struct ValuesEqual
    {
        bool operator()(const Values& left, const Values& right) const
        {
            if (left.size() != right.size())
                return false;
            for (auto l = left.begin(), r = right.begin(); l != left.end(); ++l, ++r)
                if (l->first != r->first || !OctagonEqual{}(l->second, r->second))
                    return false;
            return true;
        }
        static std::size_t retentionCost(const Values& values)
        {
            std::size_t total = sizeof(values);
            for (const auto& [version, value] : values)
                total += sizeof(version) + OctagonEqual::retentionCost(value);
            return total;
        }
    };
    summary::JournaledSet<std::set<const ICFGCycleWTO*>> widenOnly_{"widen-only", 15};
    /// Memo tables below are filled lazily by concurrent events under threads (P1); each has
    /// its own lock, and their values depend only on the program, so the fill order is irrelevant.
    std::map<const ICFGNode*, bool> onCycle_;
    std::mutex onCycleMutex_;
    bool onCycle(const ICFGNode* node);
    std::map<std::pair<const SVFVar*, const AddrStmt*>, bool> slotHoldsAllocation_;
    std::mutex slotHoldsAllocationMutex_;
    bool hostedArgvIndexBelowArgc(const GepStmt* gep, const AddrStmt* address,
                                 const ICFGNode* node, bool strict, u32_t firstSlot = 0) override;
    bool baseIsAllocation(const SVFVar* base, const AddrStmt* address); ///< cycles whose narrowing stopped decreasing (T-111)
    PackRules rules_;
    std::unique_ptr<PackSSA> ssa_;
    summary::JournaledMap<Values, OctagonEqual> values_{"pack-values", 70};
    std::map<const IntraCFGEdge*, PackRules::Assumptions> edgeAssumptions_;
    summary::JournaledValue<const ICFGNode*> current_{"current-node", nullptr, 5};
    /// Pack values of a cloned cycle-head state, keyed by the clone; clones are made and
    /// consumed within one event attempt, but the map is shared, hence the lock.
    std::map<const SVF::AbstractDomain*, Values> snapshots_;
    std::mutex snapshotsMutex_;
    Values snapshotOf(const SVF::AbstractDomain* state, const ICFGNode* head);
    void releaseCycleHeadState(const SVF::AbstractDomain* state) override;
    void dropSnapshots(const SVF::AbstractDomain* previous, const SVF::AbstractDomain* current);
    std::map<Variable, const ObjVar*> contentObjects_;
    /// Interface inputs: call-site (or callee-exit) versions feeding a
    /// formal-in (or actual-out) version, with their source node.
    std::map<PackSSA::VersionID, std::vector<std::pair<PackSSA::VersionID, const ICFGNode*>>> interface_;
    /// Packs the callees of a call may modify (transitively); other packs
    /// bypass the call from the call node to its return.
    std::map<const ICFGNode*, PackSSA::PackSet> modifiedAtReturn_;
    std::set<const ICFGNode*> recursiveReturns_;
    /// Packed memory cells an external call may write (through its arguments).
    std::map<const ICFGNode*, std::map<std::size_t, std::vector<Variable>>> externalWrites_;
    std::optional<OctagonDomain> interfaceValue(const ICFGNode* node, std::size_t pack, PackSSA::VersionID version);
    /// Statistics; atomic because concurrent events update them (reruns count again).
    std::atomic<std::size_t> relational_{0}, interval_{0}, assumptions_{0}, definedNodes_{0};
    /// Seconds spent in the relational parts (T-107 cost attribution).
    std::atomic<std::size_t> nonDecreasingNarrow_{0};
    std::atomic<double> tMerge_{0}, tStatement_{0}, tRead_{0}, tCycle_{0}, tSetup_{0};

    void computePacks();
    RelationPacking runImpactBoxAndPack(bool eager);
    void resetEagerBoxState();
    bool impactEagerPrepass_ = false;
    /// DUET and Impact's relational pass run uncached under threads; Impact's
    /// Box prepass may use the relaxed cache (Room #1220).
    bool summaryCacheUnderThreads() const override
    {
        return impactEagerPrepass_;
    }
    /// On-demand packing: keep the packs that Box-May numeric queries read.
    RelationPacking demandedPacks(RelationPacking packs);
    /// AE_PACK_ATTRIB: per Box-May query, whether eager Closure keeps the
    /// query's demanded variables together where uncapped DUET splits them, and
    /// the statements that DUET refuses at the split.
    void packAttribution(const std::set<std::pair<NodeID, NodeID>>& queries,
                         const std::function<std::set<Variable>(NodeID, NodeID)>& demandOf);
    void postCheck();
    /// Pack part of the merge: edge versions, input versions, output versions.
    void mergePacks(const ICFGNode* node);
    /// Versions a merge at node writes (incoming edge, input and output definitions).
    std::vector<PackSSA::VersionID> mergeVersions(const ICFGNode* node) const;
    /// Pack inputs of a component head at its last executed visit.
    summary::JournaledMap<std::map<const ICFGNode*, Values>, ValuesEqual> componentPackInputs_{"pack-memo-inputs", 45};
    /// Pack versions a WTO component (by head) reads that are defined outside
    /// it; memoization must compare them as well as the head's own inputs.
    std::map<const ICFGNode*, std::vector<PackSSA::VersionID>> componentReads_;
    const std::vector<PackSSA::VersionID>& componentReads(const ICFGNode* head);
    /// Whether a component (by head) defines any pack version (an absent head: true).
    std::map<const ICFGNode*, bool> componentDefines_;
    std::mutex componentMutex_; ///< guards componentReads_ and componentDefines_
    bool componentDefines(const ICFGNode* head);
    /// Integrated on-demand mode: true during the relational pass.
    bool integratedPass2_ = false;
    /// Integrated mode: the demanded Box-May queries, and the functions that
    /// hold them or call them (transitively), which never skip in pass 2.
    std::set<std::pair<NodeID, NodeID>> demandedQueries_;
    /// The demanded queries with their kind (the ledger may reset only these).
    std::set<std::tuple<unsigned, unsigned, std::string>> demandedKeys_;
    std::set<const FunObjVar*> forcedFunctions_;
    /// -ae-integrated-reuse: forced functions keep their pass-1 states. A
    /// component of a forced function re-runs if it reads or defines a selected
    /// pack, holds a demanded query, or its Box input is not covered by pass 1;
    /// a cycle re-runs from bottom on its first pass-2 entry, as in the eager run.
    std::map<const ICFGNode*, std::vector<const ICFGNode*>> componentNodes_;
    std::set<const ICFGNode*> demandNodes_;
    std::set<const ICFGNode*> resetCycles_;
    std::atomic<std::size_t> reuseResets_{0};
    void forgetNode(const ICFGNode* node);
    bool holdsDemand(const ICFGNode* head) const;
    void handleLoopOrRecursion(const ICFGCycleWTO* cycle, const CallICFGNode* caller) override;
    /// Pass-1 states of forced functions, set aside at the start of pass 2 and
    /// restored for the components that pass 2 skips as covered.
    struct Pass1State
    {
        std::optional<State> trace;
        std::optional<NodeBS> defined, support;
    };
    std::map<const ICFGNode*, Pass1State> pass1States_;
    std::atomic<std::size_t> reuseRestored_{0};
    void componentCovered(const ICFGWTOComp* comp) override;
    void resetPackState();
    void buildPackSSA();
    const OctagonDomain* value(PackSSA::VersionID version) const;
    /// The pack version a read at node sees.
    const OctagonDomain* readPack(const ICFGNode* node, std::size_t pack) const;
    /// The output version of pack at node, created on first write in a visit.
    OctagonDomain* writePack(const ICFGNode* node, std::size_t pack);
    void beginVisit(const ICFGNode* node);
    SVF::Interval nativeValue(Variable variable, const ICFGNode* node);
    void seed(OctagonDomain& pack, Variable variable, const ICFGNode* node);
    SVF::Interval reduced(Variable variable, SVF::Interval native, const ICFGNode* node) const;
    Values snapshotHead(const ICFGNode* head) const;
    bool equalValues(const Values& left, const Values& right) const;
};
}
#endif
