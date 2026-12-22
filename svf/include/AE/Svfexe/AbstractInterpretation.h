//===- AbstractInterpretation.h -- Abstract Execution----------//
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
//===----------------------------------------------------------------------===//


//
//  Created on: Jan 10, 2024
//      Author: Xiao Cheng, Jiawei Wang
// The implementation is based on
// Xiao Cheng, Jiawei Wang and Yulei Sui. Precise Sparse Abstract Execution via Cross-Domain Interaction.
// 46th International Conference on Software Engineering. (ICSE24)
//
#pragma once
#include <atomic>
#include <chrono>
#include "AE/Core/AbstractDomain.h"
#include "AE/Core/AddressDomain.h"
#include "AE/Core/BoxAddressDomain.h"
#include "AE/Core/ICFGWTO.h"
#include "AE/Core/NumericalDomain.h"
#include "AE/Svfexe/AEDetector.h"
#include "AE/Svfexe/AEStat.h"
#include "AE/Svfexe/AEWTO.h"
#include "AE/Svfexe/AbsExtAPI.h"
#include "AE/Svfexe/DepOrder.h"
#include "AE/Svfexe/DepControl.h"
#include "AE/Svfexe/SVFIRAdapter.h"
#include "AE/Svfexe/SummaryCache.h"
#include "AE/Svfexe/PreRuntime.h"
#include "AE/Svfexe/NodeSlots.h"
#include "Graphs/CallGraph.h"
#include "Graphs/SCC.h"
#include "Graphs/PAG.h"
#include "Util/SVFBugReport.h"
#include "Util/WorkList.h"
#include <algorithm>
#include <map>
#include <atomic>
#include <memory>
#include <mutex>
#include <optional>
#include <set>
#include <vector>
#include <cstdlib>
#include <cstring>

namespace SVF
{
/// I-011 (Boss #7489): the memory, initialization and pointer model. AE_I011=1 turns on its transfer functions:
/// T1 (D-079 strong writes to exact cells), T4 (reads keep the u-term; an indeterminate pointer is inv), and T3
/// keyed on inv (D-083 for inv only). Off by default; with it off the engine is unchanged.
namespace i011
{
inline bool on()
{
    static const bool v = [] { const char* e = std::getenv("AE_I011"); return e && std::strcmp(e, "1") == 0; }();
    return v;
}
/// T1: D-079 strong writes. On with AE_I011=1, or alone with AE_D079=1.
inline bool d079()
{
    static const bool v = [] { const char* e = std::getenv("AE_D079"); return on() || (e && std::strcmp(e, "1") == 0); }();
    return v;
}
} // namespace i011
} // namespace SVF

namespace SVF
{
/// AE_PHASE (Boss #6568, print only): wall-clock marks for the set-up pieces and the analysis phase.
namespace aetime
{
using Clock = std::chrono::steady_clock;
inline const Clock::time_point processStart = Clock::now(); // static initialisation, before main
inline Clock::time_point routesStart, routesEnd, phaseStart, phaseEnd;
inline double since(Clock::time_point from, Clock::time_point to)
{
    return std::chrono::duration<double>(to - from).count();
}
} // namespace aetime
} // namespace SVF

namespace SVF
{
class AbstractInterpretation;
class AbsExtAPI;
class AEStat;
/// AbstractInterpretation is same as Abstract Execution.
///
/// Owns the per-node abstract trace and exposes the read/write API
/// directly (no separate state-manager indirection).  Sparse modes are
/// implemented as subclasses that override the virtual hooks below
/// (cycle helpers, ValVar accessors, joinStates, def/use queries).
struct PackingSource;

class AbstractInterpretation
{
    friend class AEStat;
    friend class AbsExtAPI;
    friend class BufOverflowDetector;
    friend class NullptrDerefDetector;

public:
    using State = SVF::BoxAddressDomain;
    /// Overlays recorded the reach-error queries during the analysis.
    bool ovlRecordsReachError() const
    {
        return ovlRan_;
    }

    /*
     * For recursive test case
     * int demo(int a) {
        if (a >= 10000)
            return a;
            demo(a+1);
        }

        int main() {
            int result = demo(0);
        }
     * if set TOP, result = [-oo, +oo] since the return value, and any stored
     object pointed by q at *q = p in recursive functions will be set to the top
     value.
     * if set WIDEN_ONLY, result = [10000, +oo] since only widening is applied
     at the cycle head of recursive functions without narrowing.
     * if set WIDEN_NARROW, result = [10000, 10000] since both widening and
     narrowing are applied at the cycle head of recursive functions.
     * */
    enum AESparsity
    {
        Dense,
        SemiSparse,
        Sparse,
    };

    enum HandleRecur
    {
        TOP,
        WIDEN_ONLY,
        WIDEN_NARROW
    };

    enum AEFunEntryMode
    {
        MAIN,
        NO_MAIN
    };

    virtual void runOnModule();
    void setPackingSource(const PackingSource& source) { packingSource_ = &source; }

    /// Destructor
    virtual ~AbstractInterpretation();

    /// Program entry
    void analyse();

    /// Analyze all entry points (functions without callers)
    void analyzeFromAllProgEntries();

    /// Get all entry point functions (functions without callers)
    FIFOWorkList<const FunObjVar*> collectProgEntryFuns();

    /// Factory: returns the singleton instance.  The concrete class is
    /// chosen once, on first call, from `Options::AESparsity()`:
    /// the native Box semi-sparse/full-sparse implementation, or the dense
    /// Box implementation. Must be called only after option parsing.
    static AbstractInterpretation& getAEInstance();

    void addDetector(std::unique_ptr<AEDetector> detector)
    {
        detectors.push_back(std::move(detector));
    }
    const std::vector<std::unique_ptr<AEDetector>>& getDetectors() const
    {
        return detectors;
    }

    /// Retrieve SVFVar given its ID; asserts if no such variable exists
    inline const SVFVar* getSVFVar(NodeID varId) const
    {
        return svfir->getSVFVar(varId);
    }

    // ---- Domain projection access ------------------------------------

    /// Read a top-level variable's abstract value.  Dense base does a
    /// direct trace lookup; sparse subclasses override with their own
    /// definition-site lookup.
    /// All three overloads are virtual so full-sparse can route ObjVar
    /// reads through the SVFG.
    virtual SVF::Interval getInterval(const ValVar* var,
                                      const ICFGNode* node);
    /// Return the numerical payload conditional on the value being
    /// initialized. Ordinary reads use getInterval(), which applies AE's
    /// uninitialized-read policy.
    virtual SVF::Interval getDefinedInterval(
        const ValVar* var, const ICFGNode* node);
    virtual SVF::Interval getInterval(const ObjVar* var,
                                      const ICFGNode* node);
    virtual SVF::Interval getInterval(const SVFVar* var,
                                      const ICFGNode* node);
    virtual SVF::AddressSet getAddressSet(const ValVar* var,
                                          const ICFGNode* node);
    virtual SVF::AddressSet getAddressSet(const ObjVar* var,
                                          const ICFGNode* node);
    virtual SVF::AddressSet getAddressSet(const SVFVar* var,
                                          const ICFGNode* node);

    /// Whether the value is present at this node.
    virtual bool hasAbsValue(const ValVar* var, const ICFGNode* node) const;
    virtual bool hasAbsValue(const ObjVar* var, const ICFGNode* node) const;
    virtual bool hasAbsValue(const SVFVar* var, const ICFGNode* node) const;

    /// Whether an uninitialized numerical alternative is present.
    virtual bool numericalValueMayBeUninitialized(
        const ValVar* var, const ICFGNode* node) const;

    /// Write both scalar facets without constructing an intermediate value
    /// object. Sparse subclasses re-route ValVar writes to the def-site.
    virtual void updateValue(const ValVar* var,
                             const SVF::Interval& interval,
                             const SVF::AddressSet& addresses,
                             const ICFGNode* node);
    virtual void updateValue(const ObjVar* var,
                             const SVF::Interval& interval,
                             const SVF::AddressSet& addresses,
                             const ICFGNode* node);
    virtual void updateValue(const SVFVar* var,
                             const SVF::Interval& interval,
                             const SVF::AddressSet& addresses,
                             const ICFGNode* node);
    virtual void addUninitializedNumericalAlternative(
        const ValVar* var, const ICFGNode* node);

    void updateInterval(const SVFVar* var,
                        const SVF::Interval& interval,
                        const ICFGNode* node);
    void updateAddressSet(const SVFVar* var,
                          const SVF::AddressSet& addresses,
                          const ICFGNode* node);

    /// Representation-independent memory and lifetime access uses native
    /// abstract locations; no encoded integer-address protocol is exposed.
    virtual SVF::Interval getMemoryInterval(
        SVF::Location location, const ICFGNode* node);
    virtual SVF::AddressSet getMemoryAddressSet(
        SVF::Location location, const ICFGNode* node);
    virtual bool hasMemoryValue(SVF::Location location,
                                const ICFGNode* node) const;
    virtual void updateMemoryValue(SVF::Location location,
                                   const SVF::Interval& interval,
                                   const SVF::AddressSet& addresses,
                                   const ICFGNode* node);
    virtual void markFreedMemory(SVF::Location location,
                                 const ICFGNode* node);
    virtual bool isFreedMemory(SVF::Location location,
                               const ICFGNode* node) const;

    // ---- State Access -------------------------------------------------

    /// Return the authoritative complete state used for control-flow joins
    /// and fixpoint computation.
    virtual const SVF::AbstractDomain& getAbstractState(
        const ICFGNode* node) const;

    virtual bool hasAbsState(const ICFGNode* node) const;

    virtual SVF::Location locationOf(const ObjVar* object) const;
    virtual const ObjVar* objectAt(SVF::Location location) const;

    // ---- GEP / Load-Store / Type Helpers ------------------------------

    SVF::Interval getGepElementIndex(const GepStmt* gep);
    SVF::Interval getGepByteOffset(const GepStmt* gep, bool preserveSignedRange = false);
    SVF::AddressSet getGepObjAddrs(
        const ValVar* pointer, const SVF::Interval& offset,
        const ICFGNode* node);

    /// Virtual so full-sparse can layer the GepObj overlay on top.
    virtual void loadValue(const ValVar* pointer, const SVFType* accessType,
                           SVF::Interval& interval,
                           SVF::AddressSet& addresses,
                           bool& numericalMayBeUninitialized,
                           const ICFGNode* node, u64_t alignment);
    virtual void storeValue(const ValVar* pointer,
                            const SVF::Interval& interval,
                            const SVF::AddressSet& addresses,
                            const ICFGNode* node, const SVFType* accessType = nullptr,
                            u64_t alignment = 0);
    /// D-083 (Boss #7455, AE_UNKNOWN_DEREF_ALARM=1): a load or store through a pointer whose target is unknown
    /// (address Top: any object or a raw address) reports an unknown-target alarm at the node. Returns true when the
    /// rule is on and the target is unknown; the caller then writes nothing to the unknown part (store) or yields
    /// Top without reading memory (load). AE_UNKNOWN_DEREF_CENSUS=1 also records where the unknown target came from.
    /// #7466 (AE_INIT_TRUSTED=1): the cell has no value and its base has a whole-object walk default.
    bool needsWalkDefault(const ObjVar& object, const State& state) const;
    bool unknownDerefAlarm(const ValVar* pointer, const SVF::AddressSet& pointees, const ICFGNode* node, bool store);

    /// Weakens every modeled field of each possible destination object.
    void weakenByteCopyDestination(const ValVar* pointer, const ICFGNode* node);
    void printExternalWriteCensus();
    /// Weakly set to Top the cells of bytes [p, p + bytes) for each target of
    /// pointer; the whole object when the layout or the length is unknown.
    void weakenMemoryRange(const ValVar* pointer, const Interval& bytes, const ICFGNode* node);
    /// Weakly set to Top every object pointer may point to (external writes).
    void weakenExternalPointees(const ValVar* pointer, const ICFGNode* node);
    // Counted by running tasks under the pre-scheduled runtime.
    std::atomic<std::size_t> externalWritesToAllCells_{0};
    std::atomic<std::size_t> externalWritesUnknownTarget_{0};
    std::atomic<std::size_t> byteCopyUnknownTarget_{0};
    /// Weakly set to Top every object reachable from pointer (Andersen closure).
    void weakenReachableMemory(const ValVar* pointer, const ICFGNode* node);
    /// Weakly set to Top the objects the slots of pointer may point to
    /// (Andersen, one level below the slots): getline and strsep write them.
    void weakenSlotPointees(const ValVar* pointer, const ICFGNode* node);
    /// Every field of every object in pointees; Top for an unknown object.
    SVF::AddressSet interiorAddresses(const SVF::AddressSet& pointees);
    /// Set the slots of an AliasOut argument to the interior of its source
    /// (strtol's endptr, strsep's *stringp), at the return node.
    void storeExternalAlias(const CallICFGNode* call, u32_t arg, s32_t source, s32_t flags,
                            const ICFGNode* node);
    std::atomic<std::size_t> externalAliasStores_{0};
    /// Alias-output stores whose call-state join widened the stored value.
    std::atomic<std::size_t> externalAliasCallJoins_{0};
    /// Weakly set to Top every cell of the global object with this name.
    void weakenGlobalObject(const std::string& name, const ICFGNode* node);
    /// Zero every fully covered scalar cell. A missing extent means calloc.
    void zeroMemoryObject(const BaseObjVar& base, const ICFGNode* node,
                          const Interval* extent = nullptr);

    struct AllocationSizeBounds
    {
        u32_t lowerBound;
        u32_t upperBound;
    };

    AllocationSizeBounds getAllocaInstByteSize(const AddrStmt* addr);
    std::optional<AllocationSizeBounds> getAllocationSizeAt(
        const BaseObjVar& base, const ICFGNode* access, const AddrStmt*& allocation);
    /// Value of an unmodelled input (external result, root argument,
    /// unresolved call): its machine type range for integers, else Top.
    SVF::Interval unknownInterval(const SVFVar* var) const;

    const NodeSlotSet<ICFGNode>& getAnalyzedNodes() const
    {
        return allAnalyzedNodes.raw();
    }

protected:
    /// Factory-only construction. External callers use getAEInstance().
    AbstractInterpretation();
    const PackingSource* packingSource_ = nullptr;

    /// SVF's BlackHole is an explicit summary object in the current transfer
    /// policy, not AddressSet object-top. Keeping its Location concrete
    /// matches the pointer-analysis value-flow contract while AddressSet still
    /// supports object-top for clients that require arbitrary modeled objects.
    SVF::AddressSet blackHoleAddressSet() const;
    // ---- Cycle helpers implemented by Box-backed execution modes ----
    // The dense versions write only to trace[cycle_head].  The semi-sparse
    // subclass adds def-site scatter on top for body ValVars.

    /// Clone the complete cycle-head state. Sparse subclasses may first gather
    /// values held at def-sites; dense implementations clone their domain
    /// state directly.
    virtual std::unique_ptr<SVF::AbstractDomain> cloneCycleHeadState(
        const ICFGCycleWTO* cycle);
    /// Widen prev with cur; write the widened state to trace[cycle_head].
    /// Returns true when next == prev (fixpoint).  Semi-sparse subclass
    /// additionally scatters ValVars to their def-sites.
    virtual bool widenCycleState(const SVF::AbstractDomain& prev,
                                 const SVF::AbstractDomain& cur,
                                 const ICFGCycleWTO* cycle);

    /// Narrow prev with cur; write the narrowed state back.  Returns true
    /// when narrowing is disabled or the narrowed state equals prev.
    /// Semi-sparse subclass scatters the narrowed ValVars on non-fixpoint.
    /// Relational proof that a GEP on a heap allocation stays below its
    /// symbolic size (Size(o) prototype); the Box engine has none.
    virtual bool hostedArgvIndexBelowArgc(const GepStmt*, const AddrStmt*,
                                         const ICFGNode*, bool strict, u32_t firstSlot = 0);
    virtual bool relationalOffsetBelowSize(const GepStmt*, const AddrStmt*, const ICFGNode*)
    {
        return false;
    }
    virtual bool narrowCycleState(const SVF::AbstractDomain& prev,
                                  const SVF::AbstractDomain& cur,
                                  const ICFGCycleWTO* cycle);
    /// -ae-loop-skip-check: how two cycle-head copies differ.
    /// Bit 0: the Box values; bit 1: the relational pack values.
    virtual unsigned cycleHeadDifference(const SVF::AbstractDomain& left,
                                         const SVF::AbstractDomain& right) const;

protected:
    /// Representation-independent state lifecycle used by the shared WTO and
    /// call/return drivers. Dense and sparse analyses provide different
    /// storage implementations behind this small surface.
    virtual void resetAbstractState(const ICFGNode* node);
    virtual void copyAbstractState(const ICFGNode* source,
                                   const ICFGNode* destination);
    virtual std::unique_ptr<SVF::AbstractDomain> cloneAbstractState(
        const ICFGNode* node) const;

    virtual void beginAbstractState(const ICFGNode*) {}

    /// Pull-based state merge: read abstractTrace[pred] for each predecessor,
    /// apply branch refinement for conditional IntraCFGEdges, and join into
    /// abstractTrace[node]. Returns true if at least one predecessor had state.
    /// Virtual so full-sparse can layer per-MRSVFGNode obj pulls on top of the
    /// base ICFG-edge merge.
    virtual bool mergeStatesFromPredecessors(const ICFGNode* node);

    /// -ae-dep-order (DEP-ORDER.md): the facet writers and every non-writer's
    /// facet sources, built once before the analysis; null when off.
    std::unique_ptr<DepFacets> dep_;
    const DepFacets* depFacets() const
    {
        return dep_.get();
    }
    void depPrepare();
    /// D-071/D-072: reachability by control dependence, one value per basic block (DepControl.h); null when off.
    std::unique_ptr<DepControl> depCtl_;
    /// Whether node is reached under the block rule: a block member reads its block's first node; a block's first
    /// node is reached if a CD parent edge is live or the block post-dominates the entry block and the function
    /// entry has a state. Only for nodes DepControl knows (depControlled).
    bool depReached(const ICFGNode* node);
    /// AE_WPO_A=1 (owner 2026-12-23, Boss #7780, option A of #7775): the schedule is a weak partial order (W5).
    /// (a) the head's transfer is the loop snapshot (unchanged code); (b) every loop head is a memory-route stop
    /// (SparseObjGraph LoopHeadStops); (c′) a block's first node that tests a CD parent edge whose branch comes later
    /// in its loop reads that edge's liveness from the innermost loop head holding both: the head evaluates the edge
    /// at the start of each pass (wpoHeadStep), and the loop is stable only if those bits did not change.
    static bool wpoA();
    /// (c′) reader first node -> (edge, carrying head); head -> edges it evaluates. Filled by wpoPrepare.
    std::unordered_map<const ICFGNode*, std::vector<std::pair<const IntraCFGEdge*, const ICFGNode*>>> wpoBackEdges_;
    std::unordered_map<const ICFGNode*, std::vector<const IntraCFGEdge*>> wpoCarried_;
    void wpoPrepare();
    /// The carrying head's bit for edge in the current activation (evaluated now, counted, if none is stored).
    bool wpoBit(const IntraCFGEdge* edge, const ICFGNode* head);
    /// Evaluate and store the bits of head's carried edges for this activation; returns them for the stop test.
    std::vector<char> wpoHeadStep(const ICFGNode* head);
    void wpoHeadDone(const ICFGNode* head);
    /// The activation frame holding node's state (null outside overlays): the key of the stored bits.
    const void* wpoFrame(const ICFGNode* node) const;
    bool depControlled(const ICFGNode* node) const
    {
        return depCtl_ && !SVFUtil::isa<FunEntryICFGNode>(node) && node->getFun() &&
               (depCtl_->entryOf(node) || depCtl_->parents(node));
    }
    /// A CD parent edge is live: its branch node has a state and the edge is feasible there (full-sparse: the J1
    /// arm test, isArmLive).
    virtual bool depEdgeLive(const IntraCFGEdge* edge);
    /// D-072 transition gate (AE_DEP_STRICT, outside the phase): every state keeps the facet chain's lifetimes and
    /// sizes as a shadow (BoxAddressDomain::chainShadow); every read compares the route-carried value with it and
    /// aborts if the routed one is weaker (a freed object missing, a size not covering the chain's).
    bool depDual_ = false;
    void depCompareLifetime(const State& routed, SVF::Location location, const ICFGNode* node) const;
    void depCompareSize(const State& routed, std::uint32_t base, const ICFGNode* node) const;
    /// AE_DEP_STRICT: whether two states carry the same in-edge facets
    /// (reachability and bottom, lifetimes, allocation sizes, walk markers).
    virtual bool depSameFacets(const State& before, const State& after) const
    {
        (void)before;
        (void)after;
        return true;
    }

    /// Representation-independent feasibility query used by shared transfer
    /// code.  Native dense domains apply the constraint directly.
    virtual bool isBranchEdgeFeasibleAt(const IntraCFGEdge* edge,
                                        const ICFGNode* predecessor);

    bool isSwitchDefaultEdge(const IntraCFGEdge* edge) const;
    bool isSwitchBranchEdgeFeasible(const IntraCFGEdge* edge,
                                    const SVF::Interval& input) const;
    bool collectSwitchRefinement(const IntraCFGEdge* edge,
                                 SVF::AbstractDomain& state);
    bool isBackingLoadCurrent(const LoadStmt& load, const ObjVar& object,
                              const ICFGNode* branch);
    static const ValVar* nullComparisonOperand(const CmpStmt& cmp);
    bool hasUnknownPointerAddress(const AddressSet& addresses) const;
    AddressSet refineNullComparison(AddressSet addresses, bool equal) const;
    void collectNullRefinement(const ValVar* operand, bool equal,
                               const ICFGNode* predecessor, State& incoming);

    /// Collect branch-induced interval refinement after a feasible edge has
    /// been selected for normal CFG-state merging.
    bool collectBranchRefinement(const IntraCFGEdge* edge,
                                 SVF::AbstractDomain& state);

    /// Hook called by collectBranchRefinement for each object narrowed by the
    /// branch. Dense and semi-sparse implementations meet the constraint into
    /// the transient edge state; full-sparse records it for MemorySSA flow.
    virtual bool recordBranchRefinement(
        NodeID objId, const SVF::Interval& narrowed,
        SVF::AbstractDomain& state, const ICFGNode* loadIcfg,
        const ICFGNode* succ);

protected:
    /// Solve an auxiliary pass without reporting or checking test checkpoints.
    void analyseWithoutReporting();

    /// Initialize abstract state for the global ICFG node and process global
    /// statements
    virtual void handleGlobalNode();

    /// Materialise the value produced by an AddrStmt without prescribing a
    /// concrete state representation.
    virtual void initializeObjectValue(const ObjVar* object,
                                       SVF::Interval& interval,
                                       SVF::AddressSet& addresses,
                                       const ICFGNode* node);

    /// Handle a call site node: dispatch to ext-call, direct-call, or
    /// indirect-call handling
    virtual void handleCallSite(const ICFGNode* node);

    /// Handle a WTO cycle (loop or recursive function) using widening/narrowing
    /// iteration
    virtual void handleLoopOrRecursion(const ICFGCycleWTO* cycle,
                                       const CallICFGNode* caller);

    void handleWTOComponent(const ICFGWTOComp* comp, const CallICFGNode* caller,
                            bool inputInstalled = false);
    bool isInputCoveredByPreIteration(const ICFGWTOComp* comp, bool& inputInstalled);
    /// The component (its head, nested cycles and their bodies) holds a call
    /// to a defined function: the skip-internal-calls guard refuses exactly
    /// these, and the read check tags their misses refused by the same test.
    bool componentHasInternalCall(const ICFGWTOComp* comp);
    /// A top-level component skipped because its input is covered.
    virtual void componentCovered(const ICFGWTOComp*) {}
    struct ComponentRouteInput
    {
        State state;
        NodeBS support;

        bool operator==(const ComponentRouteInput& other) const
        {
            return support == other.support && state.isIdenticalTo(other.state);
        }
    };
    using ComponentRoutes = std::map<NodeID, ComponentRouteInput>;
    struct ComponentInput
    {
        State state;
        NodeBS definedValues;
        NodeBS memorySupport;
        bool hasDefinedValues;
        ComponentRoutes routes{};
        std::uint64_t gepOffsetRevision = 0;
        std::uint64_t layoutGeneration = 0;
        bool coversRoutes(const ComponentInput& current) const;
        /// Decision A: every current route source is in the stored input and its state is <= the stored one.
        bool coversRoutesLe(const ComponentInput& current) const;
    };
    /// Exact equality for summary-cache inputs: every facet of the state,
    /// including lifetimes and initialization guards.
    struct StateEqual
    {
        bool operator()(const State& left, const State& right) const
        {
            return left.isIdenticalTo(right);
        }
        static bool covers(const State& before, const State& after)
        {
            return after.isSubsetOf(before) == CheckResult::True;
        }
        static std::size_t retentionCost(const State&)
        {
            return sizeof(State) + 512;
        }
    };
    struct ComponentInputEqual
    {
        bool operator()(const ComponentInput& left, const ComponentInput& right) const
        {
            return left.hasDefinedValues == right.hasDefinedValues &&
                   left.definedValues == right.definedValues &&
                   left.memorySupport == right.memorySupport &&
                   left.gepOffsetRevision == right.gepOffsetRevision &&
                   left.layoutGeneration == right.layoutGeneration &&
                   left.state.isIdenticalTo(right.state) && left.routes == right.routes;
        }
        static std::size_t retentionCost(const ComponentInput& value)
        {
            std::size_t bytes = sizeof(ComponentInput) - sizeof(State) +
                                StateEqual::retentionCost(value.state);
            for (const auto& [id, route] : value.routes)
                bytes += sizeof(id) + sizeof(route.support) + StateEqual::retentionCost(route.state);
            return bytes;
        }
    };
    /// Changes when the PAG or the memory layout grows; summaries recorded
    /// under another generation never match.
    std::uint64_t summaryGeneration() const;
    virtual std::optional<ComponentInput> probeComponentInput(const ICFGNode* node, bool exact);
    virtual void installComponentInput(const ICFGNode* node, ComponentInput input);
    /// readAt: the node whose activation the reads resolve in (default: node itself).
    virtual void collectComponentScalarInputs(const ICFGNode*, State&, const ICFGNode* readAt = nullptr) {}
    virtual void collectComponentRouteInputs(const ICFGNode*,
            const Set<const ICFGNode*>&, ComponentRoutes&) {}
    bool hasOutsideCalleeCaller(const ICFGNode*, const Set<const ICFGNode*>&) const;

    /// v2.4 call rule, rule (ii) in counter form (Room #3174/#3249/#3255).
    /// A component that calls a defined function hits only if no function in
    /// its call closure has started an activation from a different entry
    /// since the component's last run under the same key. entryEpochs_ moves
    /// when a function's entry node runs and its output (trace, defined
    /// values, memory support, pack values) differs from the previous run's.
    /// A closure that holds a recursive function never hits: a recursive
    /// site that skipRecursiveCall skips can grow the entry without any
    /// activation (Reviewer #3255 item 1).
    struct CallClosure
    {
        std::vector<const FunObjVar*> functions;
        /// Every node of the closure's functions (decision A, Room #4614/#4618: route sources into callees).
        std::vector<const ICFGNode*> nodes;
        bool recursive = false;
    };
    /// Decision A (Room #4614): while set, collectComponentScalarInputs keeps only operands defined outside this set.
    const Set<const ICFGNode*>* memoScalarInside_ = nullptr;
    /// True under -ae-component-memo-le (decision A, Room #4614).
    static bool componentMemoLe();
    /// The memo key: head only under -ae-component-memo-le, else head and call string.
    summary::Cache::Key memoKey(const ICFGNode* head) const;
    const CallClosure& memoCallClosure(const ICFGWTOComp* comp);
    bool memoCallRuleMiss(const ICFGWTOComp* comp, const ICFGNode* head);
    void memoCallRuleRecord(const ICFGWTOComp* comp, const ICFGNode* head);
    /// After the entry node's component of fun ran: move fun's epoch if the
    /// entry output changed.
    void noteEntryRun(const FunObjVar* fun, const ICFGNode* entry);
    /// Whether the entry's output equals the one at the previous call, which
    /// it then replaces. Subclasses add their own tables (and must always
    /// update their snapshot, whatever the base returns).
    virtual bool entryOutputSame(const ICFGNode* entry);
    /// AE_MEMO_CALL_RULE_PROBE: the direct probe of each closure entry runs
    /// as a check of the epochs (Box arms only: the relational probes keep
    /// the pack memo inputs as a side effect).
    virtual bool memoEntryProbeSafe() const
    {
        return true;
    }
    std::optional<ComponentInput> memoEntryInput(const ICFGNode* entry);
    struct EntrySnapshot
    {
        std::optional<State> trace;
        std::optional<NodeBS> defined;
    };
    Map<const FunObjVar*, std::uint64_t> entryEpochs_;
    Map<const ICFGNode*, EntrySnapshot> entrySnapshots_;
    std::unordered_map<const ICFGWTOComp*, CallClosure> callClosures_;
    std::map<summary::Cache::Key, std::vector<std::uint64_t>> callRuleRecords_;
    std::map<summary::Cache::Key, std::vector<std::optional<ComponentInput>>> callRuleProbes_;

    /// Handle a function body via worklist-driven WTO traversal starting from
    /// funEntry
    void handleFunction(const ICFGNode* funEntry, const CallICFGNode* caller);

    /// Handle an ICFG node: execute statements; return true if state changed
    void handleICFGNode(const ICFGNode* node);

    /// Dispatch an SVF statement
    /// (Addr/Binary/Cmp/Load/Store/Copy/Gep/Select/Phi/Call/Ret) to its handler
    virtual void handleSVFStatement(const SVFStmt* stmt);

    void updateStateOnAddr(const AddrStmt* addr);
    static bool allocationSizeStateEnabled();
    void recordAllocationSize(const AddrStmt* addr);

    void updateStateOnBinary(const BinaryOPStmt* binary);

    void updateStateOnCmp(const CmpStmt* cmp);

    void updateStateOnLoad(const LoadStmt* load);

    void updateStateOnStore(const StoreStmt* store);

    void updateStateOnCopy(const CopyStmt* copy);

    void updateStateOnCall(const CallPE* callPE);

    void updateStateOnRet(const RetPE* retPE);

    void updateStateOnGep(const GepStmt* gep);

    void updateStateOnSelect(const SelectStmt* select);

    void updateStateOnPhi(const PhiStmt* phi);

    ICFG* icfg;
    CallGraph* callGraph;
    AEStat* stat;

    AbsExtAPI* getUtils()
    {
        return utils;
    }

    // helper functions in handleCallSite
    virtual bool isExtCall(const CallICFGNode* callNode);
    virtual void handleExtCall(const CallICFGNode* callNode);
    virtual bool isRecursiveFun(const FunObjVar* fun);
    virtual void skipRecursionWithTop(const CallICFGNode* callNode);
    virtual bool isRecursiveCallSite(const CallICFGNode* callNode,
                                     const FunObjVar*);
    virtual void handleFunCall(const CallICFGNode* callNode);

    bool skipRecursiveCall(const CallICFGNode* callNode);
    const FunObjVar* getCallee(const CallICFGNode* callNode);

    /// All nodes ever analyzed (across all entry points)
    summary::JournaledSet<NodeSlotSet<ICFGNode>> allAnalyzedNodes{"analyzed", 90};

    std::vector<std::unique_ptr<AEDetector>> detectors;
    const AddrStmt* hostedArgvAllocation(const ObjVar* object) const;
    const SVF::AddressSet& hostedArgvStrings() const;
    SVF::AddressSet hostedArgvStartupContents() const;
    mutable std::optional<SVF::AddressSet> hostedArgumentStrings;

    AbsExtAPI* utils = nullptr;

protected:

    virtual State& ensureState(const ICFGNode* node);
    virtual const State& state(const ICFGNode* node) const;
    State topState() const;
    State bottomState() const;
    std::unique_ptr<SVF::NumericalDomain> makeNumericalDomain(
        bool bottom) const;

    void assignValue(State& state, SVF::Variable variable,
                     const SVF::Interval& interval,
                     const SVF::AddressSet& addresses);
    void assignMemoryValue(State& state,
                           SVF::Variable content,
                           const SVF::Interval& interval,
                           const SVF::AddressSet& addresses);
    /// I-011 T2/T5, what wrote a pointer cell's bytes: an external model (valid pointers, `any` + null), a program
    /// store that only partly covers the cell (a mix: inv or null), or bytes of unknown origin (memcpy of an unknown
    /// source, memset, an unanalysed callee: Top).
    static constexpr char WeakenExternal = 'E', WeakenProgram = 'P', WeakenBytes = 'B', WeakenZero = 'Z';
    void weakenMemoryCell(const ObjVar& object, const AddressSet& writtenAddresses,
                          const ICFGNode* node, char kind = WeakenExternal);
    /// S1 census (Room #2369, #2385; parallel-dep-20261207/review.md, "S1
    /// census"). A walk applies one effect to every field of a base that exists
    /// when it runs, so a field created on that base later misses the effect.
    /// The first walk over a base marks it and snapshots its fields; the mark
    /// stays for the rest of the run, across routes, activations and replays
    /// (a replay repeats a walk that already marked the base). The report
    /// counts every field created on a marked base after its snapshot. It is an
    /// over-count: a later walk may have covered the field, and a field outside
    /// a partial walk's extent counts too. A walk over every cell of the
    /// layout (unknown target) marks all bases at once. Every walk site calls
    /// s1Walk or s1WalkAll; node may be null where the caller has none.
    void s1Walk(const BaseObjVar* base, const ICFGNode* node, const char* kind) const;
    void s1WalkAll(const ICFGNode* node, const char* kind) const;
    void s1Report() const;
    struct S1Mark
    {
        NodeBS fields;
        const ICFGNode* node = nullptr;
        const char* kind = nullptr;
    };
    mutable Map<NodeID, S1Mark> s1Marks_;
    mutable std::optional<S1Mark> s1AllMark_;
    mutable std::uint64_t s1Walks_ = 0;
    mutable std::mutex s1Mutex_;
    static bool isSyntheticByteTransferStore(const SVFStmt* statement);
    void inferHeapCellTypes();
    const SVFType* boxMemoryCellType(const ObjVar& object) const;
    const SVFType* inferredHeapCellType(const ObjVar& object) const;
    const SVFType* accessCellType(const ObjVar& object, const SVFType* access,
                                  u64_t alignment) const;
    NodeBS overlappingStoreCells(const SVFType* access, const ObjVar& object,
                                const SVFType* cellType = nullptr) const;
    virtual void recordMemoryDefinition(const ObjVar&, const ICFGNode*) {}
    virtual bool lacksMemoryRoute(const ObjVar&, const ICFGNode*, const State&) const
    {
        return false;
    }
    bool observeUnroutedRead(const ObjVar&, bool addressFacet, const ICFGNode*, const State&);
    void reportUnroutedReads() const;
    /// A declaration-only global (library-owned, Room #2773).
    bool externalGlobalObject(const ObjVar&) const;
    /// I-011 T7 (Boss #7611): storage the environment initialises before main (static storage, hosted argv,
    /// external globals) has F = 1, so its reads carry no u-term.
    bool environmentInitialized(const ObjVar&) const;
    /// Census of the read; true if the flag joins the full value into it.
    bool observeExternalGlobalRead(const ObjVar&, bool addressFacet, const ICFGNode*);
    std::set<std::pair<NodeID, NodeID>> externalGlobalIntegerReads_;
    std::set<std::pair<NodeID, NodeID>> externalGlobalPointerReads_;
    std::set<std::pair<NodeID, NodeID>> unroutedIntegerReads_;
    std::set<std::pair<NodeID, NodeID>> unroutedPointerReads_;
    /// Decision B (-ae-absent-top, Reviewer #4691, #4701): true if the read through pointer is a direct read of a
    /// scalar local of a recursive function (pointer is the local's own alloca) and every path from the function
    /// entry to the node writes it through that alloca. The lazy cache is guarded by recursiveMustWrittenMutex_ (C modes).
    bool recursiveLocalMustWritten(const ObjVar& object, const SVFVar* pointer, const ICFGNode* node) const;
    mutable Map<const FunObjVar*, Map<NodeID, NodeBS>> recursiveMustWritten_;
    mutable std::mutex recursiveMustWrittenMutex_;
    /// Set once every table is filled before a parallel phase; reads then take no lock.
    bool recursiveMustWrittenFrozen_ = false;
    /// The must-written table of fun, computed on first use (caller holds the lock or runs before the phase).
    const Map<NodeID, NodeBS>& recursiveMustWrittenFor(const FunObjVar* fun) const;
    /// Fill the table of every function with a local in a recursive function, then freeze.
    void precomputeRecursiveMustWritten();
    /// The four read censuses are order-free sets filled from every thread.
    std::mutex readCensusMutex_;
    bool needsWalkValue(const ObjVar& object, const State& state) const;
    void materializeWalkValue(const ObjVar& object, State& state) const;
    /// The node whose transfer this thread runs (handleICFGNode). A read of
    /// another node's state materializes a late field in a copy: other tasks
    /// may read that state at the same time (Reviewer #2440 C3).
    static const ICFGNode*& transferNode();
    void representWalkValue(const ObjVar& object, State& state) const;
    void recordWalk(State& state, const BaseObjVar& base, State::WalkEffect effect,
                    const NodeBS& fields, bool replaces = false) const;
    void recordWeakWalks(const NodeBS& destinations, const ICFGNode* node);
    /// Strong writes require a definite, non-summary, live memory cell.
    /// D-079: wholeScalarStore is the stored type of a program store (StoreStmt); with it, a field-insensitive base
    /// that is one concrete scalar written whole (Reviewer #7137 S1, S2) also takes a strong write.
    bool canStrongStore(const SVF::AddressSet& pointees,
                        const ObjVar& object, const State& state, const SVFType* wholeScalarStore = nullptr);
    /// D-079 (Reviewer #7137 S1, S2): the base is one concrete scalar location (global or local of a non-recursive
    /// function, not heap, array, struct, field object, function or hosted argv) and a store of `stored` covers it.
    bool wholeScalarBase(const BaseObjVar* base, const SVFType* stored) const;
    /// D-079 S3: the static must-write kill (pointer's points-to set is exactly one wholeScalarBase written whole).
    const BaseObjVar* staticScalarKill(const StoreStmt* store) const;
    /// The stored type of the program store being handled on this thread (D-079, S5: external models stay weak).
    static thread_local const SVFType* programStoreType_;
    /// Set by storeValue when the program store wrote its target strongly (S3 check).
    static thread_local bool programStoreStrong_;
    SVF::Variable memoryVariable(const ObjVar& object,
                                 const State& state) const;
    void assignInterval(State& state, SVF::Variable variable,
                        const SVF::Interval& interval);
    void constrainInterval(State& state, SVF::Variable variable,
                           const SVF::Interval& interval) const;
    void forgetValue(State& state,
                     SVF::Variable variable) const;
    void assumeBranch(const IntraCFGEdge* edge, State& state);

    PAG* svfir{nullptr};
    AEWTO* preAnalysis{nullptr};
    SVFIRAdapter adapter_;
    struct StaticMemoryCell
    {
        const BaseObjVar* base;
        const SVFType* heapType;
        const SVFType* boxType;
        const SVFType* access = nullptr;
        u64_t alignment = 0;
        const SVFType* accessType = nullptr;
        bool hasAccess = false;
    };
    StaticMemoryCell& staticMemoryCell(const ObjVar& object) const;
    StaticMemoryCell& createStaticMemoryCell(const ObjVar& object) const;
    mutable Map<const ObjVar*, StaticMemoryCell> staticMemoryCells_;
    Map<NodeID, const SVFType*> heapCellTypes_;
    Map<NodeID, const SVFType*> heapRecordLayouts_;
    BoxStorageConfig boxStorage_;
    AddressSetStorage addressStorage_ = AddressSetStorage::OneWithSharedOverflow;
    bool equivalentValues(const State& left, const State& right) const;

    summary::JournaledMap<NodeSlotMap<ICFGNode, State>, StateEqual> abstractTrace_{"trace", 60};
    using ComponentContext = summary::Cache::Context;
    struct ComponentMemo
    {
        summary::JournaledMap<Map<summary::Cache::Key, ComponentInput>,
                ComponentInputEqual> inputs{"memo-inputs", 40};
        summary::JournaledMap<NodeSlotMap<ICFGNode, ComponentContext>> lastContexts{"memo-contexts", 10};
    } componentMemo_;
    struct ComponentMemoCheck
    {
        std::size_t hits = 0;
        std::size_t outcomes = 0;
        std::size_t narrower = 0;
        std::size_t uncovered = 0;
        std::size_t inventory = 0;
        /// Return slots of the component's calls compared after their own
        /// component ran (AE_MEMO_RET_PHASE alignment, the v2.4 default).
        std::size_t retCompared = 0;
        std::size_t retChanged = 0;
        std::map<std::string, std::size_t> changedCells;
    };
    std::map<const ICFGNode*, ComponentMemoCheck> componentMemoChecks_;
    /// The memo check's return slots awaiting their own component (by return
    /// site): the checked head and the cells before the recompute. Cleared
    /// each pass; AE_MEMO_RET_PHASE reports those still pending and those a
    /// later recompute replaced before they were compared.
    struct MemoRetSlot
    {
        const ICFGNode* head;
        std::optional<State> trace;
        std::optional<NodeBS> defined;
    };
    std::unordered_map<const ICFGNode*, MemoRetSlot> memoRetSlots_;
    std::size_t memoRetOverwritten_ = 0;
    ComponentContext activeCallContext_;
    /// The running task's call context under the pre-scheduled runtime,
    /// else activeCallContext_.
    ComponentContext& callContext();
    /// Option C: each function's last activation context (sequential runs).
    Map<const FunObjVar*, ComponentContext> lastActivationContext_;
    /// Option C: the nodes of the component whose memo key is being collected.
    /// A return site whose call is among them reads the callee output that the
    /// component's own run produces, so its key leaves that output out.
    /// Per thread: tasks collect different components' keys at once (step 4).
    static thread_local Set<const ICFGNode*> cKeyInside_;
    void cKeyBegin(const ICFGWTOComp* comp);
    bool cKeySkipsCalleeOutput(const ICFGNode* node) const;
    struct ContextScope
    {
        ComponentContext local;
        ComponentContext* saved;
        explicit ContextScope(const ComponentContext& base);
        ~ContextScope();
        ContextScope(const ContextScope&) = delete;
        ContextScope& operator=(const ContextScope&) = delete;
    };
    /// Parallel C step 4: the activation a task belongs to (overlay chain,
    /// activation stack), captured before its DAG runs. ActTaskScope installs
    /// it on the running thread when that thread is in another activation (a
    /// worker, or a thread helping another DAG while it waits).
    struct ActTask
    {
        void* top = nullptr;
        std::vector<std::uint64_t> stack;
        std::uint32_t via = 0;
        void* forced = nullptr;
    };
    static ActTask actTaskCapture();
    struct ActTaskScope
    {
        ActTask saved;
        bool installed = false;
        explicit ActTaskScope(const ActTask& task);
        ~ActTaskScope();
        ActTaskScope(const ActTaskScope&) = delete;
        ActTaskScope& operator=(const ActTaskScope&) = delete;
    };

    // Pre-scheduled runtime (parallel-dep-20261207, Room #1577): one task DAG
    // per function body and per loop body, fixed before the fixpoint.
    struct PreList
    {
        std::vector<const ICFGWTOComp*> comps;
        pre::Dag dag;
        // Field-set keys of each component (E1), for the runtime check.
        std::vector<NodeBS> keyReads, keyAdds;
        // AE_PRE_ACCESS_CHECK: each component's whole read and write sets.
        std::vector<NodeBS> reads, writes;
        // AE_PRE_INDIRECT (Boss #7697 item 1): a list keyed by a multi-target indirect call holds one task per
        // target (comps stays empty); the DAG orders targets whose callee sets conflict.
        std::vector<const FunObjVar*> targets;
    };
    /// AE_PRE_INDIRECT=1: run the targets of a multi-target indirect call as sibling tasks (Boss #7697 item 1).
    static bool preIndirectOn();
    /// AE_SCHED_CFG=1 under -ae-dep-order (owner 2026-12-23, Boss #7906): the control-flow order with the dependence
    /// order's data. Each component of a list also waits for the components that hold ICFG predecessors of its nodes;
    /// reads, routes, merges, memos and calls stay those of the dependence order. Scheduling only.
    static bool schedCfgOn();
    struct AccessScope
    {
        bool pushed = false;
        AccessScope(const PreList& list, std::uint32_t index);
        ~AccessScope();
        AccessScope(const AccessScope&) = delete;
        AccessScope& operator=(const AccessScope&) = delete;
    };
    /// Field-set keys (Room #1688 E1). Field creation (GEP address
    /// computation, string models) and field-set walks (stores, byte-copy and
    /// zeroing models, the sparse merge, whole-layout walks on unknown
    /// targets) of the same base run in list order. Keys follow the ICFG node
    /// ids: ALL (whole-layout walks; every creator adds it), ANY (a creator
    /// with unknown bases; every per-base walk reads it), then one per base.
    /// Creations commute, so creators conflict only with walks.
    virtual void preBaseKeys(const ICFGNode* node, NodeBS& reads, NodeBS& adds);
    /// The running task's keys must cover each creation and walk; a miss is
    /// counted (AE_PRE_KEYS) and means the run is not covered by the claim.
    /// Set the read key of every base in bases (and ANY) in reads.
    static void preAddBaseReads(const NodeBS& bases, NodeBS& reads);
    static void preCheckAdd(NodeID baseId);
    static void preCheckRead(NodeID baseId);
    static void preCheckAll();
    static void preReportKeys();
    /// The node being handled on this thread (AE_PRE_KEYS_VERBOSE reports).
    static void preNoteNode(const ICFGNode* node);
    /// Whether node belongs to the cycle headed by head (nested cycles included).
    bool preInCycle(const ICFGNode* head, const ICFGNode* node) const;
    /// True when updateValue(var, interval, addresses, node) would change
    /// nothing; it only reads, since other tasks may read node at the same time.
    bool preValueUnchanged(const ValVar* var, const SVF::Interval& interval,
                           const SVF::AddressSet& addresses, const ICFGNode* node) const;
    /// A cycle head's write-back changed a value defined outside the cycle
    /// (not ordered by the DAG; counted in AE_PRE_SCATTER).
    static void preNoteOutsideWrite(bool changed);
    /// AE_PRE_SCATTER_COUNT: count write-backs outside the cycle in a
    /// sequential run as well (Room #1726).
    static bool preCountScatter();
    void preparePreCycles();
    /// AE_ACT_CENSUS (Room #1751, #1754), sequential only: reads of a node
    /// state or value that this activation of the function did not compute,
    /// classified at the activation's end.
    enum class CensusRead : std::uint8_t { Flow, Route, Arm, Value, Key };
    /// AE_ACT_EMPTY (Room #1760, #1763), sequential prototype of empty
    /// overlays: an activation starts without its function's node states.
    /// States of nodes it does not reach stay with the latest activation that
    /// reached them (moved aside, put back at the end of the analysis); a memo
    /// hit puts back the states of the head's last run.
    struct ActTables
    {
        std::optional<State> state;
        std::optional<NodeBS> defined;
        std::optional<NodeBS> support;
        std::uint64_t producer = 0;
    };
    struct ActCheckState
    {
        std::optional<State> state;
        const char* source;
        /// The other node tables a hit puts back (actPut): the defined
        /// values and, on the full-sparse engines, the memory-definition
        /// support. Absent means empty.
        std::optional<NodeBS> defined{};
        std::optional<NodeBS> support{};
    };
    using ActCheckSnapshot = std::map<const ICFGNode*, ActCheckState>;
    ActCheckSnapshot actCheckSnapshot(const ICFGWTOComp* comp) const;
    /// Compares every table a hit puts back: trace states, defined values and
    /// memory-definition support. `cells` receives per-table counts of
    /// changed and grown cells (`<table>` and `<table>-grew`).
    std::pair<bool, bool> actCheckChanged(const ICFGNode* head, const ActCheckSnapshot& expected,
                                          std::map<std::string, std::size_t>& cells) const;
    /// Counts a probe that missed only on the global layout generation or
    /// GEP-offset revision (AE_MEMO_COUNTER_MISSES).
    static void memoCounterMiss(bool gep, bool layout);
    /// Per-head probe outcome (AE_MEMO_HEAD_HITS).
    static void memoHeadProbe(NodeID head, bool hit, bool counterOnly);
    /// The node's memory-definition support in the current tables (none on
    /// engines without it).
    virtual std::optional<NodeBS> actCheckSupport(const ICFGNode*) const
    {
        return std::nullopt;
    }
    static bool actEmptyOn();
    virtual void actTake(const ICFGNode* node, ActTables& out);
    /// AE_DET_STRICT: copy the node's memory-definition support into out (no move), and drop it.
    virtual void actPeekSupport(const ICFGNode*, ActTables&) const {}
    virtual void actDropSupport(const ICFGNode*) {}
    virtual void actPut(const ICFGNode* node, ActTables& in);
    /// Parallel C overlays (AE_OVL=1 with C; Room #2090): each activation of
    /// a non-recursive, non-root function keeps its node tables in a frame.
    static bool ovlOn();
    /// AE_DET_STRICT=1 (Boss #7819, the proof's determinism adjustment): the loop-skip guard ignores the global
    /// function-entry counter, and the component memo serves identical inputs only.
    static bool detStrict();
    /// The node belongs to a function whose activations use frames.
    static bool ovlHead(const ICFGNode* node);
    virtual void ovlEnableTables();
    void ovlPrepare(const std::vector<const FunObjVar*>& roots);
    /// Reads at a return site go to the callee activation its call ran.
    struct OvlAt
    {
        NodeID saved;
        explicit OvlAt(const ICFGNode* node);
        ~OvlAt();
        OvlAt(const OvlAt&) = delete;
        OvlAt& operator=(const OvlAt&) = delete;
    };
    /// Under overlays: the previous activation from this call site (in this
    /// caller activation) ran head in the same context.
    bool ovlHitPossible(const ICFGNode* head) const;
    void ovlShadowRan(const ICFGNode* head);
    /// Step 2: memo inputs of overlay heads live in the activation frames.
    struct OvlMemo
    {
        ComponentInput input;
        std::uint64_t run = 0; // the activation whose run stored the input
    };
    /// The previous activation's memo input at head (an overlay head), or null.
    const ComponentInput* ovlMemoPrev(const ICFGNode* head) const;
    /// Store a run's memo input at head in the current activation's frame.
    void ovlMemoStore(const ICFGNode* head, ComponentInput&& input);
    /// Whether fun's nodes live in overlays (non-root, non-recursive).
    bool ovlCallee(const FunObjVar* fun) const;
    void ovlReport();
public:
    /// Exact-match activation memo (Boss #7315, Room #7309 Q2): per call string (call-site ids and callee), the
    /// entry's merged input of its last run and copies of its exit's tables. An activation whose entry input is
    /// identical (ComponentInputEqual, with the summary generation) skips the whole callee, nested callees
    /// included, and puts the exit back. On by default under overlays; AE_EXACT_MEMO=0 turns it off.
    struct ExactProbe
    {
        std::vector<NodeID> key;
        ComponentInput input;
        // The formals' CallPE values: the sparse engine reads the actuals at the call site, outside the entry merge.
        std::vector<std::pair<SVF::Interval, SVF::AddressSet>> formals;
        std::shared_ptr<const void> checkAgainst; // AE_EXACT_MEMO_CHECK: the entry this run must reproduce
        // AE_MEMO_INFLIGHT (Boss #7644): this run's in-flight record; destroying it releases the record. Declared last,
        // so it is destroyed first, while the input it points to is still alive.
        std::shared_ptr<void> inflight;
    };
    static bool exactMemoOn();
    /// AE_PRE_DIGEST_BY_INPUT (print-only, Boss #7819): note the running activation's input in its frame.
    void ovlDigestNoteInput(void* frame, const ExactProbe* probe) const; ///< null: no input (a hit, or no probe)
    /// Before the callee's components run: true on a hit (exit put back, nothing to run). On a miss, probe holds
    /// the input to store after the run.
    bool exactMemoTry(const ICFGNode* entry, void* frame, std::optional<ExactProbe>& probe);
    void exactMemoStore(const ICFGNode* entry, void* frame, ExactProbe&& probe);
protected:
    bool ovlRan_ = false;
    struct ActScope
    {
        bool active;
        void* frame = nullptr;
        bool ownsFrame = false; // item 6: a post-pass root frame, kept by no call site
        const ICFGNode* caller = nullptr;
        AbstractInterpretation* engine = nullptr;
        ActScope(AbstractInterpretation& engine, const FunObjVar* fun, const ICFGNode* entry,
                 bool root, bool recursive);
        ~ActScope();
        ActScope(const ActScope&) = delete;
        ActScope& operator=(const ActScope&) = delete;
    };
    static void actHandled(const ICFGNode* node);
    static void actRan(const ICFGNode* head);
    void actCovered(const ICFGWTOComp* comp);
    void actCoveredOverlay(const ICFGWTOComp* comp, const ICFGNode* head, void* frame);
    /// P1 (Room #1763, #1882): a hit is usable only if every node it would
    /// put back holds the run the memo entry describes; otherwise it is a miss.
    bool actHitUsable(const ICFGWTOComp* comp, const ICFGNode* head);
    /// M4 (Room #1985, #1989): true if the component can reach, through calls,
    /// a function whose entry also joins a call site outside that reach. The
    /// memo key does not cover those call sites, so such a hit is refused
    /// under empty overlays (AE_MEMO_SHARED_MISS=0 turns it off, =1 turns it
    /// on without them).
    bool memoSharedCalleeMiss(const ICFGWTOComp* comp, const ICFGNode* head);
    /// C (Room #2002, #2005, #2010): under empty overlays with AE_ENTRY_CALLER=1,
    /// a callee entry (CallPE, entry merge, entry routes) joins only the call
    /// site that activates it. Recursive functions keep the join over all call
    /// sites, since their entry needs the internal recursive call sites.
    static bool entryCallerOnly();
    // -ae-context-depth=k (Room #4845, #4910; context-depth-20261210/DESIGN.md). Depth counts the functions on
    // the analysis stack, main included (IKOS -cs); a call that would be deeper than k is an unknown call.
    /// k: 0 = the merged engine, UINT32_MAX = no cap (option C as before).
    static std::uint32_t capDepth();
    static bool capOn();
    /// D-076 (owner, Room #6895/#6914): a call into a recursive call-graph SCC is capped (Top through the cap path)
    /// and its callees are not analysed. On by default under -ae-dep-order; -ae-recursive-top=on|off overrides.
    static bool recTopOn();
    /// The cap tables are built and capped returns are handled: k is finite, or D-076 is on (R1: not only under k).
    static bool capAny()
    {
        return capOn() || recTopOn();
    }
    /// D-076: the call has a callee with a body in a recursive SCC, and none in its caller's own SCC (built by
    /// capPrepare, so read-only in the phase). Such a call is capped in every context. A binary search on the
    /// sorted ids: NodeBS::test moves a cursor inside the set, which concurrent workers raced on (TSan, Room #7893).
    bool recTopCall(const CallICFGNode* call) const
    {
        return recTopOn() && std::binary_search(recTopCalls_.begin(), recTopCalls_.end(), call->getId());
    }
    /// This call, from the current activation, would create an activation deeper than k (or is a D-076 call).
    bool capCall(const CallICFGNode* call);
    /// node is the return site of a call that capCall refuses in the current activation.
    bool cappedReturn(const ICFGNode* node);
    /// The internal callees a capped call stands for (direct, or Andersen's targets with a body).
    std::vector<const FunObjVar*> capCallees(const CallICFGNode* call) const;
    void capRecordTargets(const CallICFGNode* call);
    /// At a capped call's return site: weak markers and Top for the callees' write bases W plus extraBases (the
    /// bases routed from their exits), may-freed for their free set F (built from the model's free list).
    void capHavoc(const RetICFGNode* ret, const NodeBS& extraBases);
    /// W, F and the program's free set, built once before the analysis; read-only afterwards.
    void capPrepare();
    /// After the main fixpoint: every callee of a capped call runs once from a Top entry, in function-id order.
    void capPostPass();
    /// node is the entry of the post-pass root now running (its Top entry).
    bool capTopEntry(const ICFGNode* node);
    void capInstallTopEntry(const FunEntryICFGNode* entry);
    /// A post-pass root of an overlay function gets a frame without a caller.
    bool capRootFrame(const FunObjVar* fun) const
    {
        return capPostPassOn_.load(std::memory_order_relaxed) && capRootFun_ == fun;
    }
    Map<const FunObjVar*, NodeBS> capWrites_, capFrees_;
    Set<const FunObjVar*> capWritesAll_;
    /// D-076: the calls recTopCall caps; and per call with both body and external callees (Reviewer #6901 R2), the
    /// bases its external callees may write and whether they may write anything (a black-hole argument).
    /// recTopCalls_ is sorted and holds each id once.
    std::vector<NodeID> recTopCalls_;
    Map<NodeID, std::pair<NodeBS, bool>> capCallExtra_;
    NodeBS capProgramFrees_;
    std::mutex capTargetsMutex_;
    std::set<NodeID> capTargets_;
    std::atomic<bool> capPostPassOn_{false};
    const FunObjVar* capRootFun_ = nullptr;
    std::atomic<std::uint64_t> capCalls_{0}, capRoots_{0};
    /// Paper 2's C arm (AE_ENTRY_CALLER with AE_OVL): every run, the one-thread
    /// baseline included, follows the rules of the parallel runs (Boss #4163,
    /// #4174, #4180). AE_C_ASYM=1 restores the old one-thread rules (A/B).
    static bool cSameRules();
    bool entryJoins(const ICFGNode* entry, const ICFGNode* callSite);
    /// Values a node writes at another node's table (a ret writes the call
    /// result at its call node): the part of the W set outside the node.
    static void actOutsideWrites(const ICFGNode* node,
                                 std::vector<std::pair<const ValVar*, const ICFGNode*>>& out);
    /// Put one value of a retired table back into the live table at `at`.
    bool actPutValue(const ICFGNode* at, const ValVar* var, const ActTables& retired);
    Map<const ICFGWTOComp*, std::vector<std::pair<const ValVar*, const ICFGNode*>>> actOutside_;
    void actFinish();
    Map<const ICFGNode*, ActTables> actRetired_;
    Map<const FunObjVar*, std::vector<const ICFGNode*>> actNodes_;
    /// Value reads made by the detectors.
    struct CensusDetector
    {
        bool saved;
        CensusDetector();
        ~CensusDetector();
        CensusDetector(const CensusDetector&) = delete;
        CensusDetector& operator=(const CensusDetector&) = delete;
    };
    /// Value reads made while collecting a component-memo key.
    struct CensusKey
    {
        bool saved;
        CensusKey();
        ~CensusKey();
        CensusKey(const CensusKey&) = delete;
        CensusKey& operator=(const CensusKey&) = delete;
    };
    static bool preCensusOn();
    void preCensusPrepare();
    void preCensusReport() const;
    void preCensusRead(const ICFGNode* reader, const ICFGNode* source, CensusRead kind) const;
    void preCensusValue(const ValVar* var, const ICFGNode* reader, const ICFGNode* source) const;
    static void preCensusWrite(const ValVar* var, const ICFGNode* node);
    static void preCensusCarry(const ICFGNode* node, const std::vector<NodeID>& vars);
    static void preCensusComputed(const ICFGNode* node);
    static void preCensusCovered(const ICFGWTOComp* comp);
    struct CensusScope
    {
        bool active;
        const ICFGNode* savedAt;
        CensusScope(const FunObjVar* fun, bool recursive,
                    const std::vector<const CallICFGNode*>& context);
        ~CensusScope();
        CensusScope(const CensusScope&) = delete;
        CensusScope& operator=(const CensusScope&) = delete;
    };
    /// The call site whose actual parameter a CallPE reads (C1 census).
    struct CensusVia
    {
        const ICFGNode* saved;
        explicit CensusVia(const ICFGNode* site);
        ~CensusVia();
        CensusVia(const CensusVia&) = delete;
        CensusVia& operator=(const CensusVia&) = delete;
    };
    /// The node whose merge or transfer is reading (restored on exit).
    struct CensusAt
    {
        const ICFGNode* saved;
        explicit CensusAt(const ICFGNode* node);
        ~CensusAt();
        CensusAt(const CensusAt&) = delete;
        CensusAt& operator=(const CensusAt&) = delete;
    };
    /// AE_PRE_DIGEST (Reviewer E6): a hash of the final node states and
    /// tables with field objects named by (base, offset), printed and, with
    /// AE_PRE_DIGEST_FILE, written per node.
    void preDigest();
    /// Names of variables and nodes for the digest (before the phase under
    /// overlays, since activations digest themselves at commit).
    void preDigestNames();
    /// The sorted digest lines of node in the tables visible now.
    void preDigestLines(const ICFGNode* node, std::vector<std::string>& lines) const;
    /// E6 under overlays (parallel C step 4): each activation digests its
    /// function's nodes at commit, keyed by its full call string. A later
    /// activation with the same call string replaces the earlier one; such
    /// activations never run at once, so the last one is fixed by the schedule.
    struct OvlDigestNode
    {
        std::string node;
        std::uint64_t hash = 0;
        std::string text;
    };
    bool ovlDigestOn_ = false;
    std::vector<std::vector<const ICFGNode*>> ovlFunNodes_;
    std::mutex ovlDigestMutex_;
    std::map<std::string, std::vector<OvlDigestNode>> ovlDigest_;
    std::map<std::string, std::uint64_t> ovlDigestCount_;
    std::uint64_t ovlDigestActivations_ = 0;
    void ovlDigestActivation(const void* frame);
    /// Canonical name of a PAG object: field objects by (base, offset).
    std::string preObjectName(NodeID id) const;
    /// Canonical name of a PAG variable or ICFG node: its function and its
    /// rank inside it, since SVF numbers linked library bodies in an order
    /// that changes between processes.
    std::string preVarName(NodeID id) const;
    Map<NodeID, std::string> preVarNames_;
    Map<NodeID, std::string> preNodeNames_;
    /// Extra per-node lines of the digest (subclass tables).
    virtual void preDigestNode(const ICFGNode* node, std::vector<std::string>& lines) const;
    Map<const ICFGNode*, NodeBS> preCycleNodes_;
    struct KeyScope
    {
        const NodeBS* savedReads;
        const NodeBS* savedAdds;
        KeyScope(const NodeBS& reads, const NodeBS& adds);
        ~KeyScope();
        KeyScope(const KeyScope&) = delete;
        KeyScope& operator=(const KeyScope&) = delete;
    };
    /// Nodes a node's handling may read and write (ICFG node ids), the
    /// callees it may activate excluded.
    virtual void preNodeSets(const ICFGNode* node, NodeBS& reads, NodeBS& writes);
    /// Parallel C step 3: under C a callee entry reads only its activating
    /// call site. While set, preNodeSets leaves out an entry's reads of call
    /// sites (call edges, CallPE actuals, routes from call nodes);
    /// preEntrySiteReads adds those of one site, for the component holding it.
    bool preEntryCallerSets_ = false;
    /// AE_PRE_DUG (diagnostic, D-074 milestone 1): while set, preNodeSets leaves out the whole-state reads (phi
    /// predecessors, the call/return copy) so its reads are the dependence graph: scalar SSA, routes, CD parents.
    bool preDugMode_ = false;
    void preDugBuild();
    void preDugReport();
    /// D-074 (-ae-dep-order, AE_D074=0 turns it off): each non-recursive function with a loop gets a WTO built from
    /// its dependence graph (the intra-function edges of preNodeSets): non-trivial SCCs become cycles, decomposed
    /// recursively with a canonical head (most in-edges from inside, ties by smallest id); the head widens and
    /// narrows its own definitions.
    void d074Rebuild();
    /// D-074: the node depends on its own previous value (a phi operand defined at the node, a route from itself).
    virtual bool preSelfDependent(const ICFGNode*) const
    {
        return false;
    }
    /// AE_WPO_CHECK (print-only, Boss #7760): why `node` reads `source`'s slot: 2 a scalar operand's definition,
    /// 3 a memory route (contents, lifetimes, sizes), a branch it passed or that branch's condition, 5 a control
    /// parent's condition operand, 6 an in-edge's condition (merge feasibility), 0 none of these.
    virtual int preReadKind(const ICFGNode*, const ICFGNode*) const
    {
        return 0;
    }
    /// D-074: where a value is stored (sparse: its mapped definition node).
    virtual const ICFGNode* d074DefSite(const ValVar* var) const
    {
        return var->getICFGNode();
    }
    /// D-074: tables derived from the WTOs, rebuilt after d074Rebuild.
    virtual void d074Refresh() {}
    /// D-074: the cycles d074Rebuild made. Such a cycle runs whatever its head's state (D3: an SCC is gated by its
    /// inputs, not by its head); a pass that leaves its head unreached ends it.
    Set<const ICFGCycleWTO*> d074Cycles_;
    /// D-074: functions iterated by dependence-graph SCCs.
    Set<const FunObjVar*> d074Funs_;
    /// D-074 item 8 (Boss #6857, Reviewer #6867 W1-W5): an outermost dependence SCC runs as one sequential task with
    /// a priority worklist (Sparrow). The plan is frozen before the phase: members in the canonical decomposition
    /// order (the priority), each member's head cycle (null for a non-head), its dependents inside the SCC, and the
    /// declared sets its accesses are checked against (null: the enclosing task's).
    struct D074Plan
    {
        std::vector<const ICFGNode*> nodes;
        std::vector<const ICFGCycleWTO*> head;
        std::vector<std::vector<std::uint32_t>> succ;
        std::vector<const NodeBS*> reads, writes;
        /// Nodes other than the member where a value it defines is stored (sparse mapping); their states count as
        /// the member's output in the change test (Reviewer #6916).
        std::vector<std::vector<const ICFGNode*>> sites;
    };
    Map<const ICFGCycleWTO*, D074Plan> d074Plans_;
    void d074BindSets();
    void d074RunScc(const ICFGCycleWTO* cycle, const D074Plan& plan);
    /// AE_D074_VISITS (diagnostic): how often each node of those functions is handled, printed at exit.
    void d074Visit(const ICFGNode* node);
    void d074Report();
    virtual void preEntrySiteReads(const ICFGNode* entry, const ICFGNode* site, NodeBS& reads);
    /// Checks at node read the allocation size of every object with a
    /// non-constant size that a pointer operand may reach (Room #1763).
    void preAddAllocationSizeReads(const ICFGNode* node, NodeBS& reads);
    Map<NodeID, NodeBS> preSizeReads_;
    /// Size the node-slot tables for node ids below slots (before the phase).
    virtual void preReserve(std::size_t slots);
    void preparePreSchedule();
    void fillUndefinedValue(const ValVar* var, const SVF::Variable& variable, const ICFGNode* node);
    const PreList& preList(const void* owner) const;
    Map<const void*, PreList> preLists_;
    summary::JournaledMap<NodeSlotMap<ICFGNode, NodeBS>> definedValues_{"defined", 20};

    struct LoopAddressGrowth
    {
        std::map<SVF::Variable, u32_t> steps;
        size_t widened = 0;
    };
    // Per thread (parallel C step 4): each loop's handler sets it and widens on
    // its own thread, while other threads handle other loops.
    static thread_local LoopAddressGrowth* loopAddressGrowth_;
    /// Non-heap bases allocated with an element count other than the
    /// constant 1 (alloca T, %n): PAG folds every element onto T's fields,
    /// so one field stands for many cells and takes no strong update
    /// (Room #4816, #4824).
    std::set<NodeID> countedAllocationBases_;
    std::once_flag countedAllocationOnce_;
    void initCountedAllocationBases();
    /// -ae-loop-skip-repeat guard (v2.4.1): what a loop body pass may read
    /// that the pass itself can grow.
    struct LoopPassStamp
    {
        std::uint64_t generation = 0, gep = 0, entries = 0;
        std::map<SVF::Variable, u32_t> steps;
        size_t widened = 0;
    };
    LoopPassStamp loopPassStamp() const;
    /// Entry outputs that changed, over all functions; moves with or without
    /// the memo (noteEntryRun) and on summary replays.
    /// Atomic: paper 2's threaded runtime enters functions concurrently.
    std::atomic<std::uint64_t> entryChanges_{0};
    /// Entry runs noteEntryRun saw (AE_LOOP_SKIP_ENTRIES, Reviewer #3477 item 2).
    std::atomic<std::uint64_t> entryRunsNoted_{0};
    void widenGrowingAddresses(const State& previous, State& joined);
    bool shouldApplyNarrowing(const FunObjVar* fun);
};
} // namespace SVF
