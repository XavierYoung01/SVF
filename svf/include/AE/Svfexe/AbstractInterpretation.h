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
#include <unordered_map>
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
    /// Zero every fully covered scalar cell. A missing extent means calloc.
    void zeroMemoryObject(const BaseObjVar& base, const ICFGNode* node,
                          const Interval* extent = nullptr);

    struct AllocationSizeBounds
    {
        u32_t lowerBound;
        u32_t upperBound;
    };

    AllocationSizeBounds getAllocaInstByteSize(const AddrStmt* addr);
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
    /// A clone from cloneCycleHeadState is going away (replaced, consumed, or
    /// unwound by an abort); subclasses drop data they keyed by it.
    virtual void releaseCycleHeadState(const SVF::AbstractDomain*) {}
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
    /// A top-level component of an activation: memo probe, then the component.
    void handleTopComponent(const ICFGWTOComp* comp, const CallICFGNode* caller);
    /// Parallel phase (ParallelRuntime.h): scheduling hints of a component,
    /// node ids it is expected to read and may write. Hints change only how
    /// much work is redone, never a result.
    const par::Hints& componentHints(const ICFGWTOComp* comp);
    virtual void addNodeReadHints(const ICFGNode* node, std::vector<std::uint32_t>& reads);

    // ---- Control table (DESIGN.md §7 P2, -ae-control-table) -----------
    /// True when merges read only a predecessor's control facts (existence,
    /// bottom, lifetimes) from the control table.
    virtual bool controlFactsOnly() const
    {
        return false;
    }
    /// Rewrite the control facts of every trace key written or touched since
    /// the last sync. Called before every segment boundary, summary frame
    /// boundary and control-table read, in both modes.
    virtual void syncControl() {}
    /// A singleton's control step: write the node's predicted control facts
    /// and the flow class of each conditional in-edge.
    virtual void controlStep(const ICFGNode*) {}
    /// Print the control table's counters for pass label (when it is on).
    virtual void reportControl(const char*) {}
    /// Hint key of a node's control facts (state keys are node ids).
    static constexpr std::uint32_t controlKey(std::uint32_t id)
    {
        return id | 0x80000000u;
    }
    const par::Hints& controlHints(const ICFGNode* node);
    /// Run comp (through handleTopComponent when top), preceded by its
    /// control step when it is a singleton and the control table is on.
    void scheduleComponent(const ICFGWTOComp* comp, const CallICFGNode* caller, bool top);
    /// The singleton whose control step ran just before the running visit;
    /// its merge reads the conditional edges' flow classes from that step.
    static const ICFGNode*& controlledNode();
    struct ControlledScope
    {
        const ICFGNode* saved;
        explicit ControlledScope(const ICFGNode* node) : saved(controlledNode())
        {
            controlledNode() = node;
        }
        ~ControlledScope()
        {
            controlledNode() = saved;
        }
        ControlledScope(const ControlledScope&) = delete;
        ControlledScope& operator=(const ControlledScope&) = delete;
    };
    const std::vector<std::uint32_t>& calleeClosure(const FunObjVar* fun);
    /// Prepare shared structures for a parallel phase (lazy caches filled).
    void prepareParallelPhase();
    /// A top-level component skipped because its input is covered.
    virtual void componentCovered(const ICFGWTOComp*) {}
    struct ComponentInput
    {
        State state;
        NodeBS definedValues;
        NodeBS memorySupport;
        bool hasDefinedValues;
    };
    /// Exact equality for summary-cache inputs: every facet of the state,
    /// including lifetimes and initialization guards.
    struct StateEqual
    {
        bool operator()(const State& left, const State& right) const
        {
            return left.isIdenticalTo(right);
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
                   left.state.isIdenticalTo(right.state);
        }
        static std::size_t retentionCost(const ComponentInput& value)
        {
            return sizeof(ComponentInput) - sizeof(State) + StateEqual::retentionCost(value.state);
        }
    };
    /// Changes when the PAG or the memory layout grows; summaries recorded
    /// under another generation never match.
    std::uint64_t summaryGeneration() const;
    /// Whether the summary cache runs under threads (relaxed order, G3).
    virtual bool summaryCacheUnderThreads() const
    {
        return true;
    }
    virtual std::optional<ComponentInput> probeComponentInput(const ICFGNode* node);
    virtual void installComponentInput(const ICFGNode* node, ComponentInput input);
    virtual void collectComponentScalarInputs(const ICFGNode*, State&) {}

    /// Handle a function body via worklist-driven WTO traversal starting from
    /// funEntry
    void handleFunction(const ICFGNode* funEntry, const CallICFGNode* caller);

    /// Handle an ICFG node: execute statements; return true if state changed
    void handleICFGNode(const ICFGNode* node);

    /// Dispatch an SVF statement
    /// (Addr/Binary/Cmp/Load/Store/Copy/Gep/Select/Phi/Call/Ret) to its handler
    virtual void handleSVFStatement(const SVFStmt* stmt);

    void updateStateOnAddr(const AddrStmt* addr);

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
    static bool isSyntheticByteTransferStore(const SVFStmt* statement);
    void inferHeapCellTypes();
    const SVFType* boxMemoryCellType(const ObjVar& object) const;
    const SVFType* inferredHeapCellType(const ObjVar& object) const;
    const SVFType* accessCellType(const ObjVar& object, const SVFType* access,
                                  u64_t alignment) const;
    NodeBS overlappingStoreCells(const SVFType* access, const ObjVar& object,
                                const SVFType* cellType = nullptr) const;
    virtual void recordMemoryDefinition(const ObjVar&, const ICFGNode*) {}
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
    mutable std::mutex staticMemoryMutex_;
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
    ComponentContext activeCallContext_;
    /// The running event's calling context in a parallel phase, else the member.
    ComponentContext& callContext()
    {
        if (par::active())
            if (par::Event* event = par::current())
                return event->context;
        return activeCallContext_;
    }
    std::mutex hintMutex_;
    std::unordered_map<const ICFGWTOComp*, par::Hints> hintCache_;
    std::unordered_map<const ICFGNode*, par::Hints> controlHintCache_;
    std::unordered_map<const FunObjVar*, std::vector<std::uint32_t>> calleeClosure_;
    std::unordered_map<const FunObjVar*, std::vector<std::uint32_t>> functionNodes_;
    summary::JournaledMap<Map<const ICFGNode*, NodeBS>> definedValues_{"defined", 20};

    bool shouldApplyNarrowing(const FunObjVar* fun);
};
} // namespace SVF
