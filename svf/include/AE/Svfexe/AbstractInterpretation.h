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
#include "AE/Core/AbstractDomain.h"
#include "AE/Core/AddressDomain.h"
#include "AE/Core/BoxAddressDomain.h"
#include "AE/Core/ICFGWTO.h"
#include "AE/Core/NumericalDomain.h"
#include "AE/Svfexe/AEDetector.h"
#include "AE/Svfexe/AEStat.h"
#include "AE/Svfexe/AEWTO.h"
#include "AE/Svfexe/AbsExtAPI.h"
#include "AE/Svfexe/SVFIRAdapter.h"
#include "AE/Svfexe/SummaryCache.h"
#include "Graphs/CallGraph.h"
#include "Graphs/SCC.h"
#include "Graphs/PAG.h"
#include "Util/SVFBugReport.h"
#include "Util/WorkList.h"
#include <memory>
#include <mutex>
#include <optional>
#include <set>
#include <vector>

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

    /// Weakens every modeled field of each possible destination object.
    void weakenByteCopyDestination(const ValVar* pointer, const ICFGNode* node);
    void printExternalWriteCensus();
    /// Weakly set to Top the cells of bytes [p, p + bytes) for each target of
    /// pointer; the whole object when the layout or the length is unknown.
    void weakenMemoryRange(const ValVar* pointer, const Interval& bytes, const ICFGNode* node);
    /// Weakly set to Top every object pointer may point to (external writes).
    void weakenExternalPointees(const ValVar* pointer, const ICFGNode* node);
    std::size_t externalWritesToAllCells_ = 0;
    std::size_t externalWritesUnknownTarget_ = 0;
    std::size_t byteCopyUnknownTarget_ = 0;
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
    std::size_t externalAliasStores_ = 0;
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

    const Set<const ICFGNode*>& getAnalyzedNodes() const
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
    /// The node whose transfer or predecessor merge is running (AE_READ_CHECK).
    const ICFGNode* transferNode() const
    {
        return transferNode_;
    }
    struct TransferScope
    {
        const ICFGNode*& slot;
        const ICFGNode* saved;
        TransferScope(const ICFGNode*& s, const ICFGNode* node) : slot(s), saved(s) { slot = node; }
        ~TransferScope() { slot = saved; }
    };
    const ICFGNode* transferNode_ = nullptr;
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
        /// AE_MEMO_UNCOVERED_ROWS (diagnostic): classify an uncovered state.
        static void uncovered(const ICFGNode* node, const std::optional<State>& before,
                              const std::optional<State>& after);
        static std::size_t retentionCost(const State&)
        {
            return sizeof(State) + 512;
        }
    };
    /// Memo check of the bitset tables (diagnostic, Room #2924/#2928/#2932):
    /// missing bits (recomputed has, cached lacks) make the cell grow; extra
    /// bits (cached has, recomputed lacks) are counted and classified.
    struct DefinedBits
    {
        bool operator()(const NodeBS& left, const NodeBS& right) const
        {
            return left == right;
        }
        static void bits(const ICFGNode* node, const std::optional<NodeBS>& before,
                         const std::optional<NodeBS>& after, summary::CellChanges& changes);
    };
    struct SupportBits
    {
        bool operator()(const NodeBS& left, const NodeBS& right) const
        {
            return left == right;
        }
        static void bits(const ICFGNode* node, const std::optional<NodeBS>& before,
                         const std::optional<NodeBS>& after, summary::CellChanges& changes);
    };
    /// Kind of an extra defined bit at node: result_ret, result_ret_same,
    /// result_fill, result_other or other.
    const char* classifyExtraDefined(const ICFGNode* node, NodeID bit) const;
    /// The memo check's V1 classification names a variable by id, type and,
    /// in a relational arm, its packs.
    virtual std::string describeMemoVariable(SVF::Variable variable) const;
    virtual const char* memoCheckArm() const
    {
        return "box";
    }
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
    virtual void collectComponentScalarInputs(const ICFGNode*, State&) {}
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
        bool recursive = false;
    };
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
    summary::JournaledSet<Set<const ICFGNode*>> allAnalyzedNodes{"analyzed", 90};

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
    void weakenMemoryCell(const ObjVar& object, const AddressSet& writtenAddresses,
                          const ICFGNode* node);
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
    /// Census of the read; true if the flag joins the full value into it.
    bool observeExternalGlobalRead(const ObjVar&, bool addressFacet, const ICFGNode*);
    std::set<std::pair<NodeID, NodeID>> externalGlobalIntegerReads_;
    std::set<std::pair<NodeID, NodeID>> externalGlobalPointerReads_;
    std::set<std::pair<NodeID, NodeID>> unroutedIntegerReads_;
    std::set<std::pair<NodeID, NodeID>> unroutedPointerReads_;
    bool needsWalkValue(const ObjVar& object, const State& state) const;
    void materializeWalkValue(const ObjVar& object, State& state) const;
    void representWalkValue(const ObjVar& object, State& state) const;
    void recordWalk(State& state, const BaseObjVar& base, State::WalkEffect effect,
                    const NodeBS& fields, bool replaces = false) const;
    void recordWeakWalks(const NodeBS& destinations, const ICFGNode* node);
    /// Strong writes require a definite, non-summary, live memory cell.
    bool canStrongStore(const SVF::AddressSet& pointees,
                        const ObjVar& object, const State& state);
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
    mutable Map<const ObjVar*, StaticMemoryCell> staticMemoryCells_;
    Map<NodeID, const SVFType*> heapCellTypes_;
    Map<NodeID, const SVFType*> heapRecordLayouts_;
    BoxStorageConfig boxStorage_;
    AddressSetStorage addressStorage_ = AddressSetStorage::OneWithSharedOverflow;
    bool equivalentValues(const State& left, const State& right) const;

    summary::JournaledMap<Map<const ICFGNode*, State>, StateEqual> abstractTrace_{"trace", 60};
    using ComponentContext = summary::Cache::Context;
    struct ComponentMemo
    {
        // Function entries can replay exact outputs. Other WTO components
        // retain the existing input-coverage shortcut.
        summary::Cache activations;
        summary::JournaledMap<Map<summary::Cache::Key, ComponentInput>,
                ComponentInputEqual> inputs{"memo-inputs", 40};
        summary::JournaledMap<Map<const ICFGNode*, ComponentContext>> lastContexts{"memo-contexts", 10};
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
    summary::JournaledMap<Map<const ICFGNode*, NodeBS>, DefinedBits> definedValues_{"defined", 20};
    /// Bottom-decided branch census (diagnostic, Room #2946/#2949): the last
    /// decision on each edge from a non-Bottom predecessor state, and whether
    /// any decision pruned it on a Bottom condition or pack.
    struct BottomBranchObservation
    {
        bool last = false;
        bool ever = false;
        const char* kind = "";
    };
    std::map<const IntraCFGEdge*, BottomBranchObservation> bottomBranches_;
    void noteBranchDecision(const IntraCFGEdge* edge, const ICFGNode* predecessor, bool prunedOnBottom,
                            const char* kind);
    void reportBottomBranches(const std::string& label);
    /// A phi or select that dropped an operand Bottom in both facets while
    /// its result is not Bottom (diagnostic, the id3 control): last decision.
    std::map<const ICFGNode*, BottomBranchObservation> bottomJoins_;
    void noteJoin(const ICFGNode* node, bool dropped, const char* kind);
public:
    /// Detector-read-Bottom census (diagnostic, Room #3002/#3005): per check,
    /// visits whose operand is Bottom in the facet the check uses (addresses
    /// for a pointer, the interval otherwise) at a non-Bottom node state, and
    /// whether the last visit saw one. Read without side effects.
    void noteDetectorOperands(const ICFGNode* node, const SVFStmt* stmt, const char* kind,
                              const std::vector<const SVFVar*>& operands);
protected:
    struct BottomDetectorRead
    {
        std::size_t bottomVisits = 0;
        std::size_t otherVisits = 0;
        NodeID last = 0; ///< operand Bottom on the last visit, 0 if none
        NodeID any = 0;
    };
    std::map<std::tuple<NodeID, EdgeID, std::string>, BottomDetectorRead> bottomDetectorReads_;

    struct LoopAddressGrowth
    {
        std::map<SVF::Variable, u32_t> steps;
        size_t widened = 0;
    };
    LoopAddressGrowth* loopAddressGrowth_ = nullptr;
    void widenGrowingAddresses(const State& previous, State& joined);
    bool shouldApplyNarrowing(const FunObjVar* fun);
};
} // namespace SVF
