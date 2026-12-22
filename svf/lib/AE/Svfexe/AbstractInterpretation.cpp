//===- AbstractExecution.cpp -- Abstract Execution---------------------------------//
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
//

#include <mutex>
#include <functional>
#include "AE/Svfexe/AbstractInterpretation.h"
#include "AE/Svfexe/ReadCheck.h"
#include <chrono>
#include <cstring>
#include "AE/Svfexe/RelationalOptions.h"
#include "AE/Svfexe/QueryLedger.h"
#include "AE/Svfexe/AbsExtAPI.h"
#include "AE/Svfexe/SparseAbstractInterpretation.h"
#include "Graphs/CallGraph.h"
#include "Graphs/PAG.h"
#include "Util/Options.h"
#include "Util/WorkList.h"
#include "WPA/Andersen.h"
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <algorithm>
#include <cstdio>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
#include <memory>
#include <set>
#include <utility>
#include <sys/resource.h>
#include <atomic>

using namespace SVF;
using namespace SVFUtil;
namespace SVF { void aeLoopProfileActivation(const FunObjVar* fun); namespace loopspan { void report();
void indirectSpanAdd(const CallICFGNode* call, std::size_t targets, double wall, double span, double maxSpan,
                     const std::string& slowest); } }
namespace
{
// Determinism diagnostics (Boss #6301/#6304, test only).
// AE_DET_TRACE=<file>: one line per activation and per indirect call, for first-divergence diffs between runs.
// AE_DET_SORT_CALLEES=1: visit an indirect call's Andersen targets in id order instead of hash-set order.
std::FILE* detTrace()
{
    static std::FILE* file = std::getenv("AE_DET_TRACE") ? std::fopen(std::getenv("AE_DET_TRACE"), "w") : nullptr;
    return file;
}
std::mutex detTraceMutex;
bool detSortCallees()
{
    static const bool on = std::getenv("AE_DET_SORT_CALLEES") != nullptr;
    return on;
}
// AE_PRE_INDIRECT (Boss #7697 item 1): indirect calls whose targets ran as one target list.
std::atomic<std::uint64_t>& indirectRuns()
{
    static std::atomic<std::uint64_t> runs{0};
    return runs;
}
} // namespace
namespace
{
std::mutex& componentMemoMutex()
{
    static std::mutex mutex;
    return mutex;
}
void fieldCensus(PAG* pag, const char* when);
} // namespace


namespace
{
// Diagnostic only (Room #4516): AE_VISIT_COUNTS=1 counts handleICFGNode calls per node and per function and
// prints the totals at exit. Names and locations are captured on a node's first visit.
struct VisitCounts
{
    struct Entry { unsigned long long n = 0; std::string fun, loc; unsigned id = 0; };
    std::unordered_map<const SVF::ICFGNode*, Entry> nodes;
    std::mutex mutex; // taken only with several threads (Boss #7735: per-function visits at T8)
    ~VisitCounts()
    {
        if (nodes.empty())
            return;
        std::map<std::string, unsigned long long> funs;
        std::vector<const Entry*> all;
        for (const auto& [node, entry] : nodes)
        {
            funs[entry.fun] += entry.n;
            all.push_back(&entry);
        }
        std::sort(all.begin(), all.end(), [](const Entry* a, const Entry* b) { return a->n > b->n; });
        for (const auto& [fun, n] : funs)
            fprintf(stderr, "AE_VISIT_FUN %s %llu\n", fun.c_str(), n);
        for (std::size_t i = 0; i < all.size() && i < 80; ++i)
            fprintf(stderr, "AE_VISIT_NODE %llu %u %s %s\n", all[i]->n, all[i]->id, all[i]->fun.c_str(),
                    all[i]->loc.c_str());
    }
};
// Diagnostic (Room #4634/#4637): AE_MEMO_TIMING=1 prints the time and count of component cover checks at exit.
struct MemoTiming
{
    unsigned long long checks = 0, hits = 0, routeNodes = 0, routeSources = 0, insideNodes = 0;
    double total = 0, probe = 0, scalars = 0, routes = 0, compare = 0;
    ~MemoTiming()
    {
        if (checks)
            fprintf(stderr, "AE_MEMO_TIMING checks=%llu hits=%llu total=%.3fs probe=%.3fs scalars=%.3fs routes=%.3fs "
                    "compare=%.3fs insideNodes=%llu routeNodes=%llu routeSources=%llu\n", checks, hits, total, probe,
                    scalars, routes, compare, insideNodes, routeNodes, routeSources);
    }
};
MemoTiming& memoTiming()
{
    static MemoTiming timing;
    return timing;
}
using MemoClock = std::chrono::steady_clock;
double memoSince(MemoClock::time_point t) { return std::chrono::duration<double>(MemoClock::now() - t).count(); }
const bool memoTimingOn = std::getenv("AE_MEMO_TIMING") != nullptr;

VisitCounts& visitCounts()
{
    static VisitCounts counts;
    return counts;
}
} // namespace

static const Option<bool> ComponentMemoEnabled(
    "ae-component-memo",
    "Reuse completed WTO components when their memo inputs match",
    true);
static const Option<bool> ComponentMemoCheckOption(
    "ae-component-memo-check",
    "Reexecute component memo hits and count changed states and query outcomes",
    false);
static const Option<bool> ComponentMemoRoutesOption(
    "ae-component-memo-routes",
    "Include external sources of routes into a loop body in its component memo key",
    true);
static const Option<bool> ComponentMemoSkipSharedCalls(
    "ae-component-memo-skip-shared-calls",
    "Recompute components containing a call to a function also called outside the component (v2.3 guard; v2.4 uses -ae-component-memo-call-rule)",
    false);
static const Option<bool> ComponentMemoSkipInternalCalls(
    "ae-component-memo-skip-internal-calls",
    "Recompute components that can write a separate internal call return slot (v2.3 guard; v2.4 uses -ae-component-memo-call-rule)",
    false);
static const Option<bool> ComponentMemoCallRule(
    "ae-component-memo-call-rule",
    "A component that calls a defined function hits only if no function it can reach through calls has started from a new entry since its last run (rule (ii), counter form)",
    true);
static const Option<bool> ComponentMemoExactLoadInputs(
    "ae-component-memo-exact-load-inputs",
    "Require exact memo inputs for loads and external model calls",
    true);
static const Option<bool> ComponentMemoInvalidateReturns(
    "ae-component-memo-invalidate-returns",
    "Invalidate a component's memo result when a call replaces its return state",
    true);
static const Option<bool> ComponentMemoLe(
    "ae-component-memo-le",
    "Decision A (Room #4614): skip a top-level component when every input from outside it (scalars defined outside, routes into it and into its callees, at current values) is <= the stored input; key is the head only",
    true);
static const Option<bool> ComponentMemoGEPOffsets(
    "ae-component-memo-gep-offsets",
    "Invalidate component memo hits when detector GEP offsets change",
    true);

SVF::AddressSet AbstractInterpretation::blackHoleAddressSet() const
{
    const auto* object = SVFUtil::dyn_cast<ObjVar>(
                             svfir->getGNode(PAGBase::BlackHole));
    if (!object)
    {
        assert(false && "PAG has no BlackHole object");
        std::abort();
    }
    return SVF::AddressSet::singleton(adapter_.location(*object));
}

void AbstractInterpretation::handleGlobalNode()
{
    const ICFGNode* node = icfg->getGlobalICFGNode();
    abstractTrace_.insert_or_assign(node, topState());
    for (const SVFStmt* statement : node->getSVFStmts())
        handleSVFStatement(statement);

    if (const auto* variable = SVFUtil::dyn_cast<ValVar>(
                                   svfir->getGNode(PAG::getPAG()->getBlkPtr())))
        updateValue(variable, SVF::Interval::top(),
                    blackHoleAddressSet(), node);

}

void AbstractInterpretation::initializeObjectValue(
    const ObjVar* object, SVF::Interval& interval, SVF::AddressSet& addresses,
    const ICFGNode* node)
{
    interval = SVF::Interval::bottom();
    addresses = SVF::AddressSet::bottom();

    const BaseObjVar* base = PAG::getPAG()->getBaseObject(object->getId());

    if (base->isBlackHoleObj())
    {
        addresses = blackHoleAddressSet();
        return;
    }
    if (base->isConstDataOrConstGlobal() || base->isConstantArray() ||
            base->isConstantStruct())
    {
        if (const auto* integer = SVFUtil::dyn_cast<ConstIntObjVar>(object))
            interval =
                SVF::Interval::singleton(SVFIRAdapter::integerConstant(*integer));
        else if (const auto* floating =
                     SVFUtil::dyn_cast<ConstFPObjVar>(object))
            interval = SVFIRAdapter::floatingConstant(floating->getFPValue());
        else if (SVFUtil::isa<ConstNullPtrObjVar>(object))
            addresses = SVF::AddressSet::singleton(SVF::Location::null());
        else if (!SVFUtil::isa<GlobalObjVar>(object))
            interval = SVF::Interval::top();
        if (!interval.isBottom() || !addresses.isBottom())
            return;
    }
    addresses = SVF::AddressSet::singleton(adapter_.location(*object));
}

void AbstractInterpretation::runOnModule()
{
    stat->startClk();
    utils = new AbsExtAPI(this);
    utils->collectCheckPoint();
    analyse();
    utils->checkPointAllSet();
    stat->endClk();
    stat->finializeStat();
    if (Options::PStat())
        stat->performStat();
    for (auto& detector : detectors)
        detector->reportBug();
}

AbstractInterpretation::AbstractInterpretation()
    : adapter_(*PAG::getPAG())
{
    if (Options::AEHashStorage())
    {
        boxStorage_ = {BoxStorage::Hash, BoxStorage::Hash};
        addressStorage_ = AddressSetStorage::Hash;
    }
    else
    {
        switch (Options::AESparsity())
        {
        case AESparsity::SemiSparse:
            boxStorage_ = {BoxStorage::Hash, BoxStorage::Page8};
            addressStorage_ = AddressSetStorage::FourWithPrivateOverflow;
            break;
        case AESparsity::Sparse:
            boxStorage_ = {BoxStorage::Page16, BoxStorage::Page16};
            break;
        default:
            boxStorage_ = {BoxStorage::Page4, BoxStorage::Page16};
            break;
        }
    }
    stat = new AEStat(this);
    // Run Andersen's pointer analysis and build WTO
    svfir = PAG::getPAG();
    icfg = svfir->getICFG();
    preAnalysis = new AEWTO(svfir, icfg);
    callGraph = preAnalysis->getCallGraph();
    icfg->updateCallGraph(callGraph);
    preAnalysis->initWTO();
    inferHeapCellTypes();
}

/// Factory: first call allocates the concrete subclass based on
/// Options::AESparsity(); all subsequent calls return the same instance.
/// Must only be called after the option parser has populated AESparsity.
AbstractInterpretation& AbstractInterpretation::getAEInstance()
{
    static AbstractInterpretation* instance = []() -> AbstractInterpretation*
    {
        // Packed Octagon overlay (D-043); Box mode never reaches it.
        if (RelationalOptions::Enabled())
            return makeRelationalInterpretation();
        switch (Options::AESparsity())
        {
        case AESparsity::SemiSparse:
            return new SemiSparseAbstractInterpretation();
        case AESparsity::Sparse:
            return new FullSparseAbstractInterpretation();
        case AESparsity::Dense:
        default:
            return new AbstractInterpretation();
        }
    }();
    return *instance;
}

/// Destructor
AbstractInterpretation::~AbstractInterpretation()
{
    delete utils;
    delete stat;
    delete preAnalysis;
}

/// Collect entry point functions for analysis.
/// In main mode, entry is main/svf.main. In no-main mode,
/// entries are SCCs with no external caller in the Andersen-resolved CallGraph.
FIFOWorkList<const FunObjVar*> AbstractInterpretation::collectProgEntryFuns()
{
    FIFOWorkList<const FunObjVar*> entryFunctions;
    const bool mainEntry = Options::AEFunEntry() == AEFunEntryMode::MAIN;
    Set<NodeID> visitedEntrySCCs;
    auto* callGraphSCC = preAnalysis->getCallGraphSCC();

    for (auto it = callGraph->begin(); it != callGraph->end(); ++it)
    {
        const CallGraphNode* cgNode = it->second;
        const FunObjVar* fun = cgNode->getFunction();

        // Skip declarations
        if (fun->isDeclaration())
            continue;

        if (mainEntry)
        {
            if (SVFUtil::isProgEntryFunction(fun))
            {
                entryFunctions.push(fun);
                break;
            }
        }
        else
        {
            NodeID repNodeId = callGraphSCC->repNode(cgNode->getId());
            if (visitedEntrySCCs.count(repNodeId))
                continue;

            const NodeBS& cgSCCNodes = callGraphSCC->subNodes(repNodeId);
            bool hasExternalCaller = false;
            for (NodeID nodeId : cgSCCNodes)
            {
                const CallGraphNode* sccNode = callGraph->getGNode(nodeId);
                for (auto inEdge : sccNode->getInEdges())
                {
                    if (!cgSCCNodes.test(inEdge->getSrcID()))
                    {
                        hasExternalCaller = true;
                        break;
                    }
                }
                if (hasExternalCaller)
                    break;
            }

            if (hasExternalCaller)
                continue;

            visitedEntrySCCs.insert(repNodeId);
            const FunObjVar* entryFun = fun;
            for (NodeID nodeId : cgSCCNodes)
            {
                const FunObjVar* sccFun =
                    callGraph->getGNode(nodeId)->getFunction();
                if (SVFUtil::isProgEntryFunction(sccFun))
                {
                    entryFun = sccFun;
                    break;
                }
            }
            entryFunctions.push(entryFun);
        }
    }

    if (mainEntry && entryFunctions.empty())
    {
        SVFUtil::errs() << SVFUtil::errMsg(
                            "AE -ae-fun-entry=main requires a program entry function, but "
                            "main/svf.main was not found.\n");
        assert(false &&
               "No program entry function found for -ae-fun-entry=main");
        abort();
    }

    return entryFunctions;
}

/// Program entry - entry policy is selected by -ae-fun-entry.
/// The memo check compares the return slots of a recomputed component's
/// calls after their own component ran (Room #3246 item 2, Reviewer #3255
/// item 3): resumeCall writes them during the recompute, a hit leaves them.
/// AE_MEMO_RET_PHASE=0 compares them when the component ends, as in v2.3.
static bool memoRetPhase()
{
    static const bool on = []
    {
        const char* text = std::getenv("AE_MEMO_RET_PHASE");
        return !text || std::strcmp(text, "0") != 0;
    }();
    return on;
}
/// AE_MEMO_CHANGED_KEYS (diagnostic): print each changed cell of a check,
/// and each return-slot comparison.
static bool memoChangedKeys()
{
    static const bool on = std::getenv("AE_MEMO_CHANGED_KEYS") != nullptr;
    return on;
}
/// AE_MEMO_CALL_RULE_PROBE (diagnostic): at each hit the call rule allows,
/// probe every closure entry directly and count disagreements with the
/// epochs (Reviewer #3255 item 1: the probe checks the counter).
static bool memoCallRuleProbe()
{
    static const bool on = std::getenv("AE_MEMO_CALL_RULE_PROBE") != nullptr;
    return on;
}
namespace callrule
{
std::uint64_t candidates = 0, refused = 0, recursive = 0, noRecord = 0;
std::uint64_t closureFunctions = 0, epochMoves = 0, entryRuns = 0;
std::uint64_t probeChecks = 0, probeDisagree = 0, probeGrew = 0;
double ruleSeconds = 0;
} // namespace callrule

/// AE_ACTIVATIONS (diagnostic): activations per function (handleFunction
/// calls, summary replays included), printed per pass; E-153 compares
/// stripcc's is_in_quote and find_first_quote with IKOS's 108.
static bool activationCounts()
{
    static const bool on = std::getenv("AE_ACTIVATIONS") != nullptr;
    return on;
}
static std::map<std::string, std::uint64_t>& activations()
{
    static std::map<std::string, std::uint64_t> counts;
    return counts;
}

void AbstractInterpretation::analyse()
{
    static unsigned pass = 0;
    const std::string label = std::to_string(++pass);
    componentMemoChecks_.clear();
    if (summary::summaryCacheRequested())
    {
        SVFUtil::errs() << "-ae-summary-cache was removed (Room #4724)\n";
        std::exit(2);
    }
    if (ComponentMemoCheckOption() && memoRetPhase())
        summary::changedKeyRowsFlag() = true;
    analyzeFromAllProgEntries();
    aetime::phaseEnd = aetime::Clock::now();
    // AE_PHASE (Boss #6568, print only): frontend = process start to the sparse engine's SVFG build (front end,
    // PAG, Andersen, ICFG/WTO); routes = SVFG, content routes and meta graph; prepare = global node, dep-order
    // preparation (registration, CD), cap and schedule build (AE_PRE_SCHEDULE seconds) up to the first root;
    // phase = the fixpoint over all roots. Reporting after the phase is total wall minus setup_s minus phase_s.
    {
        const bool routes = aetime::routesEnd != aetime::Clock::time_point{};
        const auto frontEnd = routes ? aetime::routesStart : aetime::processStart;
        const auto prepStart = routes ? aetime::routesEnd : aetime::processStart;
        SVFUtil::errs() << "AE_PHASE pass=" << label
                        << " setup_s=" << aetime::since(aetime::processStart, aetime::phaseStart)
                        << " frontend_s=" << aetime::since(aetime::processStart, frontEnd)
                        << " routes_s=" << (routes ? aetime::since(aetime::routesStart, aetime::routesEnd) : 0.0)
                        << " prepare_s=" << aetime::since(prepStart, aetime::phaseStart)
                        << " phase_s=" << aetime::since(aetime::phaseStart, aetime::phaseEnd) << '\n';
        if (pre::kindsOn())
            SVFUtil::errs() << "AE_PRE_KINDTIME stmt_excl_s=" << pre::kindTime.stmt << " call_excl_s=" << pre::kindTime.call
                            << " loop_excl_s=" << pre::kindTime.loop << " in_outer_loops_s=" << pre::kindTime.inLoops
                            << " phase_s=" << aetime::since(aetime::phaseStart, aetime::phaseEnd) << '\n';
    }
    fieldCensus(svfir, "end");
    if (pre::tablesFrozen)
        SVFUtil::errs() << "AE_DEP_FROZEN growth=" << pre::grewAfterFreezeCount()
                        << " layout=" << adapter_.memoryLayout().cells().size() << '\n';
    if (ComponentMemoEnabled() && ComponentMemoCallRule())
        SVFUtil::outs() << "AE_MEMO_CALL_RULE pass=" << label << " candidates=" << callrule::candidates
                        << " refused=" << callrule::refused << " recursive=" << callrule::recursive
                        << " no_record=" << callrule::noRecord << " closure_functions=" << callrule::closureFunctions
                        << " entry_runs=" << callrule::entryRuns << " epoch_moves=" << callrule::epochMoves
                        << " probe_checks=" << callrule::probeChecks << " probe_disagree=" << callrule::probeDisagree
                        << " probe_grew=" << callrule::probeGrew
                        << " rule_s=" << callrule::ruleSeconds << '\n';
    // AE_LOOP_SKIP_ENTRIES (Reviewer #3477 item 2): the entry runs the loop-skip
    // guard saw and the changes it counted; equal counts mean every run counted.
    if (Options::LoopSkipRepeat() || Options::LoopSkipCheck())
        SVFUtil::outs() << "AE_LOOP_SKIP_ENTRIES pass=" << label << " runs=" << entryRunsNoted_.load()
                        << " changes=" << entryChanges_.load() << '\n';
    if (activationCounts())
    {
        for (const auto& [name, count] : activations())
            SVFUtil::outs() << "AE_ACTIVATIONS pass=" << label << " fun=" << name << " count=" << count << '\n';
        activations().clear();
    }
    if (ComponentMemoCheckOption())
    {
        std::size_t hits = 0, narrower = 0, uncovered = 0, outcomes = 0, inventory = 0;
        std::size_t retCompared = 0, retChanged = 0;
        for (const auto& [head, check] : componentMemoChecks_)
        {
            retCompared += check.retCompared;
            retChanged += check.retChanged;
            hits += check.hits;
            narrower += check.narrower;
            uncovered += check.uncovered;
            outcomes += check.outcomes;
            inventory += check.inventory;
            static const bool all = std::getenv("AE_MEMO_HEADS_ALL") != nullptr;
            if (!all && !check.narrower && !check.uncovered && !check.outcomes && !check.inventory)
                continue;
            SVFUtil::outs() << "AE_COMPONENT_MEMO_HEAD pass=" << label
                            << " head=" << head->getId() << " function=" << head->getFun()->getName()
                            << " hits=" << check.hits << " narrower=" << check.narrower
                            << " uncovered=" << check.uncovered
                            << " outcomes=" << check.outcomes << " inventory=" << check.inventory;
            for (const auto& [table, count] : check.changedCells)
                SVFUtil::outs() << ' ' << table << '=' << count;
            SVFUtil::outs() << '\n';
        }
        SVFUtil::outs() << "AE_COMPONENT_MEMO_CHECK pass=" << label
                        << " heads=" << componentMemoChecks_.size() << " hits=" << hits
                        << " narrower=" << narrower << " uncovered=" << uncovered
                        << " outcomes=" << outcomes
                        << " inventory=" << inventory << '\n';
        if (memoRetPhase())
            SVFUtil::outs() << "AE_MEMO_RET_PHASE pass=" << label << " compared=" << retCompared
                            << " changed=" << retChanged << " pending=" << memoRetSlots_.size()
                            << " overwritten=" << memoRetOverwritten_ << '\n';
    }
    memoRetSlots_.clear();
    memoRetOverwritten_ = 0;
}

std::uint64_t AbstractInterpretation::summaryGeneration() const
{
    return (static_cast<std::uint64_t>(svfir->getTotalNodeNum()) << 32) ^
           static_cast<std::uint64_t>(adapter_.memoryLayout().cells().size());
}

void AbstractInterpretation::analyseWithoutReporting()
{
    AEStat passStat(this);
    AbsExtAPI passAPI(this);
    auto* savedStat = stat;
    auto* savedAPI = utils;
    stat = &passStat;
    utils = &passAPI;
    analyse();
    utils = savedAPI;
    stat = savedStat;
}

/// Analyze the entry functions selected by collectProgEntryFuns().
/// Abstract state is shared across entry points so that functions analyzed from
/// earlier entries are not re-analyzed from scratch.
void AbstractInterpretation::printExternalWriteCensus()
{
    // Census of direct calls to externals without a write model (Room
    // #2253/#2260): which pointer arguments are written and under which rule,
    // which are exempt and why, and which point to memory holding pointers.
    auto* pta = preAnalysis->getPointerAnalysis();
    const auto holdsPointers = [&](const SVFVar* arg)
    {
        for (NodeID id : pta->getPts(arg->getId()))
        {
            if (svfir->isNullOrBlkObj(id) || !svfir->getObjVar(id))
                continue;
            const BaseObjVar* base = svfir->getBaseObject(id);
            const SVFType* type = base->getType();
            if (!type)
                continue;
            if (type->isPointerTy())
                return true;
            for (const SVFType* element : type->getTypeInfo()->getFlattenElementTypes())
                if (element && element->isPointerTy())
                    return true;
        }
        return false;
    };
    static const char* ruleNames[] = {"whole", "bounded", "nested", "alias-out", "exempt-annotation",
                                      "exempt-readonly", "exempt-list"
                                     };
    struct CalleeCensus
    {
        std::string kind;
        std::size_t calls = 0;
        std::map<u32_t, std::string> rules;
        std::set<u32_t> multiLevel;
        std::set<u32_t> unknown;
    };
    std::map<std::string, CalleeCensus> callees;
    std::size_t calls = 0, ruleCount[7] = {}, multiLevel = 0, globalModel = 0, globalUnmodelled = 0;
    std::size_t unknownTargets = 0, noTargets = 0;
    // Room #2297/#2300: outputs of these externals with an empty Andersen set
    // that later reach a store's pointer operand (through copy, gep, phi or
    // select). The AE reads them as unknown; Andersen and the memory SSA give
    // the store no target, so a write through them is not seen.
    std::size_t emptyReturns = 0, emptyReturnStores = 0, emptySlotLoads = 0, emptySlotLoadStores = 0;
    NodeBS writtenSlots;
    const auto reachesStore = [&](const SVFVar* start)
    {
        NodeBS seen;
        std::vector<SVFVar*> pending{const_cast<SVFVar*>(start)};
        while (!pending.empty())
        {
            SVFVar* var = pending.back();
            pending.pop_back();
            if (seen.test_and_set(var->getId()) == false)
                continue;
            if (var->hasIncomingEdges(SVFStmt::Store))
                for (const SVFStmt* store : var->getIncomingEdges(SVFStmt::Store))
                    if (store->getDstNode() == var)
                        return true;
            for (auto kind : {SVFStmt::Copy, SVFStmt::Gep, SVFStmt::Phi, SVFStmt::Select})
                if (var->hasOutgoingEdges(kind))
                    for (const SVFStmt* edge : var->getOutgoingEdges(kind))
                        pending.push_back(edge->getDstNode());
        }
        return false;
    };
    for (auto it = icfg->begin(); it != icfg->end(); ++it)
    {
        const auto* call = SVFUtil::dyn_cast<CallICFGNode>(it->second);
        const FunObjVar* callee = call ? call->getCalledFunction() : nullptr;
        const auto kind = ExtAPI::getExtAPI()->externalWriteKind(callee);
        if (kind == ExtAPI::NoExternalWrite)
            continue;
        // An unmodelled pointer return that Andersen resolves to nothing.
        if (const SVFVar* ret = call->getRetICFGNode()->getActualRet())
            if (ret->isPointer() && pta->getPts(ret->getId()).empty())
            {
                ++emptyReturns;
                if (reachesStore(ret))
                    ++emptyReturnStores;
            }
        const auto writes = ExtAPI::getExtAPI()->externalArgWrites(call);
        const bool globals = !ExtAPI::getExtAPI()->externalGlobalWrites(callee).empty();
        const bool unmodelledGlobals = ExtAPI::getExtAPI()->writesUnmodelledGlobals(callee);
        if (writes.empty() && !globals && !unmodelledGlobals)
            continue;
        ++calls;
        globalModel += globals;
        globalUnmodelled += unmodelledGlobals;
        CalleeCensus& entry = callees[ExtAPI::externalBaseName(callee->getName())];
        entry.kind = kind == ExtAPI::ExternalBody ? "body" : "decl";
        ++entry.calls;
        for (const ExternalArgWrite& write : writes)
        {
            ++ruleCount[write.rule];
            entry.rules[write.arg] = ruleNames[write.rule];
            if (write.rule <= ExternalArgWrite::AliasOut && holdsPointers(call->getArgument(write.arg)))
            {
                ++multiLevel;
                entry.multiLevel.insert(write.arg);
            }
            if (write.rule <= ExternalArgWrite::AliasOut)
            {
                if (holdsPointers(call->getArgument(write.arg)))
                    for (NodeID id : pta->getPts(call->getArgument(write.arg)->getId()))
                        if (!svfir->isNullOrBlkObj(id) && svfir->getObjVar(id))
                        {
                            const BaseObjVar* base = svfir->getBaseObject(id);
                            writtenSlots |= svfir->getAllFieldsObjVars(base);
                            writtenSlots.set(base->getId());
                            writtenSlots.set(id);
                        }
                const auto& points = pta->getPts(call->getArgument(write.arg)->getId());
                if (pta->containBlackHoleNode(points))
                {
                    ++unknownTargets;
                    entry.unknown.insert(write.arg);
                }
                else if (points.empty())
                    ++noTargets;
            }
        }
    }
    for (const SVFStmt* stmt : svfir->getSVFStmtSet(SVFStmt::Load))
    {
        const auto* load = SVFUtil::cast<LoadStmt>(stmt);
        const SVFVar* value = load->getLHSVar();
        if (!value->isPointer() || !pta->getPts(value->getId()).empty())
            continue;
        if (!pta->getPts(load->getRHSVar()->getId()).toNodeBS().intersects(writtenSlots))
            continue;
        ++emptySlotLoads;
        if (reachesStore(value))
            ++emptySlotLoadStores;
    }
    for (const auto& [name, entry] : callees)
    {
        SVFUtil::outs() << "AE_EXT_WRITE callee=" << name << " kind=" << entry.kind << " calls=" << entry.calls << " args:";
        for (const auto& [arg, rule] : entry.rules)
            SVFUtil::outs() << ' ' << arg << '=' << rule << (entry.multiLevel.count(arg) ? "(holds-pointers)" : "")
                            << (entry.unknown.count(arg) ? "(unknown-target)" : "");
        SVFUtil::outs() << '\n';
    }
    SVFUtil::outs() << "AE_EXT_WRITE_SUMMARY flag=" << (Options::ExtUnmodelledWrites() ? "on" : "off")
                    << " calls=" << calls << " callees=" << callees.size()
                    << " whole=" << ruleCount[ExternalArgWrite::Whole]
                    << " bounded=" << ruleCount[ExternalArgWrite::Bounded]
                    << " nested=" << ruleCount[ExternalArgWrite::Nested]
                    << " alias_out=" << ruleCount[ExternalArgWrite::AliasOut]
                    << " exempt_annotation=" << ruleCount[ExternalArgWrite::ExemptAnnotation]
                    << " exempt_readonly=" << ruleCount[ExternalArgWrite::ExemptReadOnly]
                    << " exempt_list=" << ruleCount[ExternalArgWrite::ExemptList]
                    << " written_holding_pointers=" << multiLevel
                    << " unknown_target_args=" << unknownTargets << " no_target_args=" << noTargets
                    << " global_model_calls=" << globalModel
                    << " unmodelled_global_calls=" << globalUnmodelled
                    << " empty_pts_returns=" << emptyReturns
                    << " empty_pts_returns_stored_through=" << emptyReturnStores
                    << " empty_pts_slot_loads=" << emptySlotLoads
                    << " empty_pts_slot_loads_stored_through=" << emptySlotLoadStores << '\n';
}

namespace
{
// AE_FIELD_CENSUS (Boss #6423, D-069 cost): the field objects the total
// prefill rule would create. A base b that is field-sensitive gets one field
// per offset in [0, maxOffset(b)-1] (offset 0 is the base itself under
// -ff-eq-base). "prefill" creates them all, prints time and peak RSS, exits.
std::size_t peakRssBytes()
{
    struct rusage usage{};
    getrusage(RUSAGE_SELF, &usage);
#if defined(__APPLE__)
    return static_cast<std::size_t>(usage.ru_maxrss);
#else
    return static_cast<std::size_t>(usage.ru_maxrss) * 1024;
#endif
}

void fieldCensus(PAG* pag, const char* when)
{
    const char* mode = std::getenv("AE_FIELD_CENSUS");
    if (!mode)
        return;
    std::size_t bases = 0, insensitive = 0, dummy = 0, heap = 0, gep = 0;
    std::size_t total = 0, missing = 0, ownedFields = 0;
    std::size_t hist[6] = {0, 0, 0, 0, 0, 0}; // 1, 2-8, 9-64, 65-511, 512, >512
    const bool ffEqBase = Options::FirstFieldEqBase();
    std::vector<const BaseObjVar*> sensitive;
    for (const auto& item : *pag)
    {
        const SVFVar* var = item.second;
        if (SVFUtil::isa<GepObjVar>(var))
        {
            ++gep;
            continue;
        }
        const auto* base = SVFUtil::dyn_cast<BaseObjVar>(var);
        if (!base)
            continue;
        ++bases;
        dummy += SVFUtil::isa<DummyObjVar>(base);
        heap += SVFUtil::isa<HeapObjVar>(base);
        if (base->isFieldInsensitive())
        {
            ++insensitive;
            continue;
        }
        const u32_t max = base->getMaxFieldOffsetLimit();
        hist[max <= 1 ? 0 : max <= 8 ? 1 : max <= 64 ? 2 : max < 512 ? 3 : max == 512 ? 4 : 5]++;
        const std::size_t want = max - (ffEqBase ? 1 : 0);
        total += want;
        std::size_t have = 0;
        for (u32_t off = ffEqBase ? 1 : 0; off < max; ++off)
            have += pag->getGepObjNodeMap().count(std::make_pair(base->getId(), static_cast<APOffset>(off)));
        ownedFields += have;
        missing += want - have;
        sensitive.push_back(base);
    }
    SVFUtil::errs() << "AE_FIELD_CENSUS when=" << when << " bases=" << bases << " insensitive=" << insensitive
                    << " dummy=" << dummy << " heap=" << heap << " gep_objs=" << gep
                    << " rule_fields=" << total << " existing_in_rule=" << ownedFields << " missing=" << missing
                    << " max1=" << hist[0] << " max2_8=" << hist[1] << " max9_64=" << hist[2]
                    << " max65_511=" << hist[3] << " max512=" << hist[4] << " max_gt512=" << hist[5]
                    << " rss=" << peakRssBytes() << '\n';
    if (std::string(mode) != "prefill" || std::string(when) != "start")
        return;
    const auto t0 = std::chrono::steady_clock::now();
    const std::size_t rss0 = peakRssBytes();
    for (const BaseObjVar* base : sensitive)
    {
        for (u32_t off = 0; off < base->getMaxFieldOffsetLimit(); ++off)
            pag->getGepObjVar(base, static_cast<APOffset>(off));
        pag->getAllFieldsObjVars(base);
    }
    const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::size_t after = 0;
    for (const auto& item : *pag)
        after += SVFUtil::isa<GepObjVar>(item.second);
    SVFUtil::errs() << "AE_FIELD_PREFILL gep_objs=" << after << " created=" << (after - gep) << " seconds=" << secs
                    << " rss_before=" << rss0 << " rss_after=" << peakRssBytes() << '\n';
    std::exit(0);
}
} // namespace

void AbstractInterpretation::analyzeFromAllProgEntries()
{
    initCountedAllocationBases();
    // Trust assumption (v2.3, Room #2221/#2225): an external function reached
    // only through a function pointer runs no model, so its writes are not
    // applied. Every run prints the indirect calls with an external target
    // whose model writes memory (decided by the ExtAPI write annotations);
    // a flagged program's verdicts are withheld. AE_IND_EXT_REPORT=1 lists
    // every external indirect target, =exit stops after the report.
    static bool reported = false;
    if (!reported)
    {
        reported = true;
        const char* report = std::getenv("AE_IND_EXT_REPORT");
        const auto writes = [](const FunObjVar* fun)
        {
            if (fun->getName() == "set_value")
                return true;
            for (const std::string& annotation : ExtAPI::getExtAPI()->getExtFuncAnnotations(fun))
                for (const char* kind : {"MEMCPY", "MEMSET", "STRCPY", "STRCAT", "STORE_TOP", "SCANF",
                                         "ALLOC_HEAP_ARG", "OVERWRITE"})
                    if (annotation.find(kind) != std::string::npos)
                        return true;
            return false;
        };
        std::size_t indirect = 0, withExternal = 0, mixed = 0, used = 0, writing = 0;
        for (auto it = icfg->begin(); it != icfg->end(); ++it)
        {
            const auto* call = SVFUtil::dyn_cast<CallICFGNode>(it->second);
            if (!call || call->getCalledFunction() || !callGraph->hasIndCSCallees(call))
                continue;
            ++indirect;
            std::size_t internal = 0, external = 0, written = 0;
            std::string names;
            for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
            {
                (callee->isDeclaration() ? external : internal) += 1;
                if (!callee->isDeclaration())
                    continue;
                const bool w = writes(callee);
                written += w;
                names += " " + callee->getName() + (w ? "(writes)" : "");
            }
            if (!external)
                continue;
            ++withExternal;
            mixed += internal != 0;
            const bool result = call->getRetICFGNode()->getActualRet() != nullptr;
            used += result;
            writing += written != 0;
            if (written || report)
                SVFUtil::outs() << (written ? "AE_IND_EXT_WRITES" : "AE_IND_EXT") << " call=" << call->getId()
                                << " fun=" << (call->getFun() ? call->getFun()->getName() : "?")
                                << " internal=" << internal << " external=" << external << " result=" << result
                                << " ext:" << names << '\n';
        }
        SVFUtil::outs() << "AE_IND_EXT_SUMMARY indirect_calls=" << indirect << " with_external=" << withExternal
                        << " mixed=" << mixed << " with_result=" << used << " writing=" << writing
                        << (writing ? " FLAGGED: verdicts withheld (external writes through a pointer are not applied)"
                            : "") << '\n';
        printExternalWriteCensus();
        if (report && std::string(report) == "exit")
            std::exit(0);
    }
    // Collect all entry point functions
    FIFOWorkList<const FunObjVar*> entryFunctions = collectProgEntryFuns();

    if (entryFunctions.empty())
    {
        assert(false && "No entry functions found for analysis");
        return;
    }
    fieldCensus(svfir, "start");
    // handle Global ICFGNode of SVFModule
    handleGlobalNode();
    const ICFGNode* globalNode = icfg->getGlobalICFGNode();
    depPrepare();
    if (capAny() && capWrites_.empty())
        capPrepare();
    d074Rebuild();
    if (pre::threads() > 0)
    {
        preparePreSchedule();
        pre::beginPhase();
    }
    else if (preCountScatter() || cSameRules())
        preparePreCycles(); // C: the unchanged-write skip applies at one thread too
    preCensusPrepare();
    {
        std::vector<const FunObjVar*> roots;
        FIFOWorkList<const FunObjVar*> copy = entryFunctions;
        while (!copy.empty())
            roots.push_back(copy.pop());
        ovlPrepare(roots);
        if (ovlOn() && pre::threads() > 1 && ComponentMemoCheckOption())
        {
            SVFUtil::errs() << "AE_OVL: the memo check runs at one thread (its journal and counts are shared)\n";
            std::exit(2);
        }
    }
    aetime::phaseStart = aetime::Clock::now();
    while (!entryFunctions.empty())
    {
        const FunObjVar* entryFun = entryFunctions.pop();
        const FunEntryICFGNode* funEntry = icfg->getFunEntryICFGNode(entryFun);
        // Selected roots have no caller transfer to define their arguments.
        // Inputs are unknown values, unlike uninitialized object contents.
        // Match upstream's type-directed policy for external pointer inputs.
        const SVFVar* hostedArgc = nullptr;
        if (RelationalOptions::HostedArgv())
            for (const auto* edge : funEntry->getOutEdges())
                for (const auto* stmt : edge->getDstNode()->getSVFStmts())
                    if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(stmt);
                            address && address->isHostedArgv())
                        hostedArgc = address->getArrSize().front();
        for (const SVFVar* argument : funEntry->getFormalParms())
        {
            if (argument == hostedArgc)
                updateInterval(argument, Interval::closed(Rational(0),
                    Rational(std::numeric_limits<std::int32_t>::max())), globalNode);
            else if (argument->getType()->isPointerTy())
                updateAddressSet(argument, blackHoleAddressSet(), globalNode);
            else
                updateInterval(argument, unknownInterval(argument), globalNode);
        }
        copyAbstractState(globalNode, funEntry);
        handleFunction(funEntry, nullptr);
    }
    // -ae-context-depth: the callees of capped calls, each once from a Top entry, in function-id order.
    if (capOn())
        capPostPass();
    if (pre::threads() > 0)
    {
        pre::endPhase();
        pre::printStats();
        if (preIndirectOn())
            std::fprintf(stderr, "AE_PRE_INDIRECT_RUNS calls=%llu\n", (unsigned long long)indirectRuns().load());
        loopspan::report();
        preReportKeys();
    }
    else if (preCountScatter())
        preReportKeys();
    preCensusReport();
    actFinish();
    ovlReport();
    preDigest();
    SVFUtil::outs() << "AE_EXT_WRITE_FALLBACK unknown_target=" << externalWritesUnknownTarget_
                    << " all_cells=" << externalWritesToAllCells_
                    << " bytecopy=" << byteCopyUnknownTarget_
                    << " alias_stores=" << externalAliasStores_
                    << " alias_call_joins=" << externalAliasCallJoins_ << '\n';
    s1Report();
    preDugReport();
    d074Report();
    reportUnroutedReads();
}

/// Given a cmp operand, walk its SSA def edge to find the LoadStmt that
/// produced it. This lets us trace back to the ObjVar in memory so that
/// branch narrowing can refine the stored value.
///
/// Example: for `%cmp = icmp sgt %a, 5` where `%a = load i32, ptr %p`,
/// calling findBackingLoad(%a) returns the LoadStmt, and we can then
/// narrow the ObjVar behind %p.
///
static unsigned integerWidth(const SVFVar& variable)
{
    const auto* type = SVFUtil::dyn_cast<SVFIntegerType>(variable.getType());
    if (!type)
        return 0;
    return type->getBitWidth() ? type->getBitWidth() : type->getByteSize() * 8;
}

static bool usesWideInteger(const SVFVar& variable)
{
    return integerWidth(variable) > 64;
}

/// Follows one level of CopyStmt (e.g., zext/sext) if the load is not
/// directly on the cmp operand. Returns nullptr if no load is found.
static const LoadStmt* findBackingLoad(const SVFVar* var)
{
    if (var->getInEdges().empty())
        return nullptr;
    SVFStmt* inStmt = *var->getInEdges().begin();
    if (const LoadStmt* ls = SVFUtil::dyn_cast<LoadStmt>(inStmt))
        return ls;
    if (const CopyStmt* cs = SVFUtil::dyn_cast<CopyStmt>(inStmt))
    {
        const SVFVar* src = cs->getRHSVar();
        if (!src->getInEdges().empty())
            return SVFUtil::dyn_cast<LoadStmt>(*src->getInEdges().begin());
    }
    return nullptr;
}

bool AbstractInterpretation::isBackingLoadCurrent(
    const LoadStmt& load, const ObjVar& object, const ICFGNode* branch)
{
    if (!SVFIRAdapter::isCompatibleMemoryAccess(load.getLHSVar()->getType(),
                                               SVFIRAdapter::memoryCellType(object)))
        return false;
    const auto* base = svfir->getBaseObject(object.getId());
    auto* pta = preAnalysis->getPointerAnalysis();
    FIFOWorkList<const ICFGNode*> pending;
    NodeBS visited;
    pending.push(branch);
    while (!pending.empty())
    {
        const ICFGNode* node = pending.pop();
        if (!visited.test_and_set(node->getId()))
            continue;
        if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
        {
            pending.push(ret->getCallICFGNode());
            continue;
        }
        // AE has no mod/ref summary at this point. Calls may overwrite
        // the object after the load, including through other functions.
        if (SVFUtil::isa<CallICFGNode>(node))
            return false;
        const auto& statements = node->getSVFStmts();
        auto statement = statements.rbegin();
        for (; statement != statements.rend() && *statement != &load; ++statement)
        {
            const auto* store = SVFUtil::dyn_cast<StoreStmt>(*statement);
            if (!store)
                continue;
            const PointsTo& targets = pta->getPts(store->getLHSVarID());
            if (targets.empty() || pta->containBlackHoleNode(targets))
                return false;
            for (NodeID target : targets)
                if (!svfir->isNullOrBlkObj(target) &&
                        svfir->getBaseObject(target) == base)
                    return false;
        }
        if (statement != statements.rend())
            continue;

        bool hasPredecessor = false;
        for (const ICFGEdge* edge : node->getInEdges())
            if (SVFUtil::isa<IntraCFGEdge>(edge) &&
                    edge->getSrcNode()->getFun() == branch->getFun())
            {
                pending.push(edge->getSrcNode());
                hasPredecessor = true;
            }
        if (!hasPredecessor)
            return false;
    }
    return true;
}

/// Compute the interval constraint on one cmp operand given the predicate,
/// branch direction (succ), which side it is on, and the other operand's
/// interval. Returns top if no useful narrowing is possible.
///
/// Called from collectBranchRefinement for each non-constant operand that has a
/// backing load. Given a branch condition like:
///
///   %cmp = icmp sgt %a, 5       ;  a > 5
///   br i1 %cmp, label %T, %F
///
/// On the true branch (succ=1), operand %a (isLHS=true) is constrained to
/// [6, +inf). On the false branch (succ=0), %a is constrained to (-inf, 5].
/// The result is used to narrow the ObjVar behind %a's load.
static SVF::Interval computeCmpConstraint(s32_t predicate, s64_t succ,
        bool isLHS, const SVF::Interval& self, const SVF::Interval& other,
        bool wide)
{
    // Normalize: always reason from the LHS perspective.
    // If we are the RHS operand, swap the predicate direction.
    if (!isLHS)
    {
        // a > b from b's perspective: b < a
        static const Map<s32_t, s32_t> swapPred =
        {
            {CmpStmt::ICMP_EQ, CmpStmt::ICMP_EQ},
            {CmpStmt::ICMP_NE, CmpStmt::ICMP_NE},
            {CmpStmt::ICMP_SGT, CmpStmt::ICMP_SLT},
            {CmpStmt::ICMP_SGE, CmpStmt::ICMP_SLE},
            {CmpStmt::ICMP_SLT, CmpStmt::ICMP_SGT},
            {CmpStmt::ICMP_SLE, CmpStmt::ICMP_SGE},
            {CmpStmt::ICMP_UGT, CmpStmt::ICMP_ULT},
            {CmpStmt::ICMP_UGE, CmpStmt::ICMP_ULE},
            {CmpStmt::ICMP_ULT, CmpStmt::ICMP_UGT},
            {CmpStmt::ICMP_ULE, CmpStmt::ICMP_UGE},
            {CmpStmt::FCMP_OEQ, CmpStmt::FCMP_OEQ},
            {CmpStmt::FCMP_UEQ, CmpStmt::FCMP_UEQ},
            {CmpStmt::FCMP_OGT, CmpStmt::FCMP_OLT},
            {CmpStmt::FCMP_OGE, CmpStmt::FCMP_OLE},
            {CmpStmt::FCMP_OLT, CmpStmt::FCMP_OGT},
            {CmpStmt::FCMP_OLE, CmpStmt::FCMP_OGE},
            {CmpStmt::FCMP_UGT, CmpStmt::FCMP_ULT},
            {CmpStmt::FCMP_UGE, CmpStmt::FCMP_ULE},
            {CmpStmt::FCMP_ULT, CmpStmt::FCMP_UGT},
            {CmpStmt::FCMP_ULE, CmpStmt::FCMP_UGE},
            {CmpStmt::FCMP_ONE, CmpStmt::FCMP_ONE},
            {CmpStmt::FCMP_UNE, CmpStmt::FCMP_UNE},
        };
        auto it = swapPred.find(predicate);
        if (it == swapPred.end())
            return SVF::Interval::top();
        predicate = it->second;
    }

    // If false branch, negate the predicate.
    if (succ == 0)
    {
        static const Map<s32_t, s32_t> negPred =
        {
            {CmpStmt::ICMP_EQ, CmpStmt::ICMP_NE},
            {CmpStmt::ICMP_NE, CmpStmt::ICMP_EQ},
            {CmpStmt::ICMP_SGT, CmpStmt::ICMP_SLE},
            {CmpStmt::ICMP_SGE, CmpStmt::ICMP_SLT},
            {CmpStmt::ICMP_SLT, CmpStmt::ICMP_SGE},
            {CmpStmt::ICMP_SLE, CmpStmt::ICMP_SGT},
            {CmpStmt::ICMP_UGT, CmpStmt::ICMP_ULE},
            {CmpStmt::ICMP_UGE, CmpStmt::ICMP_ULT},
            {CmpStmt::ICMP_ULT, CmpStmt::ICMP_UGE},
            {CmpStmt::ICMP_ULE, CmpStmt::ICMP_UGT},
            {CmpStmt::FCMP_OEQ, CmpStmt::FCMP_ONE},
            {CmpStmt::FCMP_UEQ, CmpStmt::FCMP_UNE},
            {CmpStmt::FCMP_OGT, CmpStmt::FCMP_OLE},
            {CmpStmt::FCMP_OGE, CmpStmt::FCMP_OLT},
            {CmpStmt::FCMP_OLT, CmpStmt::FCMP_OGE},
            {CmpStmt::FCMP_OLE, CmpStmt::FCMP_OGT},
            {CmpStmt::FCMP_UGT, CmpStmt::FCMP_ULE},
            {CmpStmt::FCMP_UGE, CmpStmt::FCMP_ULT},
            {CmpStmt::FCMP_ULT, CmpStmt::FCMP_UGE},
            {CmpStmt::FCMP_ULE, CmpStmt::FCMP_UGT},
            {CmpStmt::FCMP_ONE, CmpStmt::FCMP_OEQ},
            {CmpStmt::FCMP_UNE, CmpStmt::FCMP_UEQ},
        };
        auto it = negPred.find(predicate);
        if (it == negPred.end())
            return SVF::Interval::top();
        predicate = it->second;
    }

    if (wide && predicate >= CmpStmt::ICMP_UGT && predicate <= CmpStmt::ICMP_ULE)
    {
        const auto isNonnegative = [](const Interval& interval)
        {
            return interval.lower().isFinite() && interval.lower().value().sign() >= 0;
        };
        const auto isNegative = [](const Interval& interval)
        {
            return interval.upper().isFinite() && interval.upper().value().sign() < 0;
        };
        if (!(isNonnegative(self) && isNonnegative(other)) &&
                !(isNegative(self) && isNegative(other)))
            return SVF::Interval::top();
    }
    // Now compute the constraint on LHS given: LHS <predicate> other
    SVF::Interval result = self;
    switch (predicate)
    {
    case CmpStmt::ICMP_EQ:
    case CmpStmt::FCMP_OEQ:
    case CmpStmt::FCMP_UEQ:
        result.meetWith(other);
        break;
    case CmpStmt::ICMP_NE:
    case CmpStmt::FCMP_ONE:
    case CmpStmt::FCMP_UNE:
    case CmpStmt::FCMP_FALSE:
    case CmpStmt::FCMP_TRUE:
        // Disequality does not narrow the memory interval.
        return SVF::Interval::top();
    case CmpStmt::ICMP_UGT:
    case CmpStmt::ICMP_SGT:
    case CmpStmt::FCMP_OGT:
    case CmpStmt::FCMP_UGT:
        if (!other.lower().isFinite())
            return result;
        result.meetWith(
            SVF::Interval(SVF::Bound::finite(other.lower().value(), true),
                          SVF::Bound::plusInfinity()));
        break;
    case CmpStmt::ICMP_UGE:
    case CmpStmt::ICMP_SGE:
    case CmpStmt::FCMP_OGE:
    case CmpStmt::FCMP_UGE:
        if (!other.lower().isFinite())
            return result;
        result.meetWith(
            SVF::Interval(SVF::Bound::finite(other.lower().value(),
                                             other.lower().isStrict()),
                          SVF::Bound::plusInfinity()));
        break;
    case CmpStmt::ICMP_ULT:
    case CmpStmt::ICMP_SLT:
    case CmpStmt::FCMP_OLT:
    case CmpStmt::FCMP_ULT:
        if (!other.upper().isFinite())
            return result;
        result.meetWith(
            SVF::Interval(SVF::Bound::minusInfinity(),
                          SVF::Bound::finite(other.upper().value(), true)));
        break;
    case CmpStmt::ICMP_ULE:
    case CmpStmt::ICMP_SLE:
    case CmpStmt::FCMP_OLE:
    case CmpStmt::FCMP_ULE:
        if (!other.upper().isFinite())
            return result;
        result.meetWith(
            SVF::Interval(SVF::Bound::minusInfinity(),
                          SVF::Bound::finite(other.upper().value(),
                                             other.upper().isStrict())));
        break;
    default:
        return SVF::Interval::top();
    }
    return result;
}

bool AbstractInterpretation::isSwitchDefaultEdge(const IntraCFGEdge* edge) const
{
    const auto* branch = SVFUtil::cast<BranchStmt>(
                             edge->getSrcNode()->getSVFStmts().back());
    return branch->getSuccessor(0) == edge->getDstNode();
}

bool AbstractInterpretation::isSwitchBranchEdgeFeasible(
    const IntraCFGEdge* edge, const SVF::Interval& input) const
{
    if (input.isBottom())
        return false;
    if (edge->getCondition()->getType()->getByteSize() > sizeof(s64_t))
        return true;
    const auto* branch = SVFUtil::cast<BranchStmt>(
                             edge->getSrcNode()->getSVFStmts().back());
    u64_t matchedCases = 0;
    for (u32_t i = 1; i < branch->getNumSuccessors(); ++i)
    {
        const SVF::Rational value(branch->getSuccessorCondValue(i));
        if (input.contains(value))
        {
            if (branch->getSuccessor(i) == edge->getDstNode())
                return true;
            ++matchedCases;
        }
    }
    if (!isSwitchDefaultEdge(edge))
        return false;
    if (!input.lower().isFinite() || !input.upper().isFinite())
        return true;
    const SVF::Rational span = input.upper().value() - input.lower().value();
    return span >= SVF::Rational(static_cast<s64_t>(matchedCases));
}

bool AbstractInterpretation::collectSwitchRefinement(
    const IntraCFGEdge* edge, SVF::AbstractDomain& state)
{
    // BranchStmt only records exact case values up to 64 bits.
    if (integerWidth(*edge->getCondition()) > 64 || isSwitchDefaultEdge(edge))
        return true;
    const auto* branch = SVFUtil::cast<BranchStmt>(
                             edge->getSrcNode()->getSVFStmts().back());
    u32_t caseCount = 0;
    s64_t caseValue = 0;
    for (u32_t i = 1; i < branch->getNumSuccessors(); ++i)
        if (branch->getSuccessor(i) == edge->getDstNode())
        {
            ++caseCount;
            caseValue = branch->getSuccessorCondValue(i);
        }
    if (caseCount != 1)
        return true;
    const LoadStmt* load = findBackingLoad(edge->getCondition());
    if (!load)
        return true;
    const SVF::AddressSet targets = getAddressSet(load->getRHSVar(), load->getICFGNode());
    if (!targets.isSingleton() || targets.hasUnknownObject())
        return true;
    const ObjVar* object = objectAt(*targets.begin());
    if (object && !svfir->isNullOrBlkObj(object->getId()) &&
            isBackingLoadCurrent(*load, *object, edge->getSrcNode()))
        return recordBranchRefinement(object->getId(),
                                      SVF::Interval::singleton(SVF::Rational(caseValue)), state,
                                      load->getICFGNode(), edge->getDstNode());
    return true;
}

const ValVar* AbstractInterpretation::nullComparisonOperand(const CmpStmt& cmp)
{
    if (!RelationalOptions::NullableExternalReturns() ||
            (cmp.getPredicate() != CmpStmt::ICMP_EQ &&
             cmp.getPredicate() != CmpStmt::ICMP_NE))
        return nullptr;
    for (u32_t i = 0; i < 2; ++i)
    {
        const ValVar* candidate = cmp.getOpVar(1 - i);
        if ((cmp.getOpVarID(i) == PAGBase::NullPtr ||
                SVFUtil::isa<ConstNullPtrValVar>(cmp.getOpVar(i))) &&
                candidate->isPointer())
            return candidate;
        const auto* integer = SVFUtil::dyn_cast<ConstIntValVar>(cmp.getOpVar(i));
        if (!integer || !integer->getIntegerLiteral().fitsSigned64 ||
                integer->getSExtValue() != 0 ||
                candidate->getInEdges().size() != 1)
            continue;
        const auto* cast = SVFUtil::dyn_cast<CopyStmt>(*candidate->getInEdges().begin());
        if (cast && cast->getCopyKind() == CopyStmt::PTRTOINT_LOSSLESS)
            return cast->getRHSVar();
    }
    return nullptr;
}

bool AbstractInterpretation::hasUnknownPointerAddress(const AddressSet& addresses) const
{
    return !addresses.isFinite() ||
           std::any_of(addresses.begin(), addresses.end(), [&](Location location)
    {
        const ObjVar* object = objectAt(location);
        const BaseObjVar* base = object ? svfir->getBaseObject(object->getId()) : nullptr;
        return base && base->isBlackHoleObj();
    });
}

AddressSet AbstractInterpretation::refineNullComparison(AddressSet addresses,
                                                        bool equal) const
{
    if (equal)
    {
        return addresses.contains(Location::null()) ||
               hasUnknownPointerAddress(addresses)
               ? AddressSet::singleton(Location::null()) : AddressSet::bottom();
    }
    AddressSet constraint = AddressSet::objectTop();
    constraint.joinWith(AddressSet::rawTop());
    addresses.meetWith(constraint);
    return addresses;
}

void AbstractInterpretation::collectNullRefinement(
    const ValVar* operand, bool equal, const ICFGNode* predecessor,
    State& incoming)
{
    if (incoming.isBottom())
        return;
    auto refine = [&](Variable variable)
    {
        const AddressSet value = incoming.addressSet(variable);
        if (incoming.hasValue(variable) && !value.isBottom())
        {
            const AddressSet narrowed = refineNullComparison(value, equal);
            if (!narrowed.isBottom())
                incoming.setAddressSet(variable, narrowed);
        }
    };
    if (adapter_.contains(*operand))
        refine(adapter_.variable(*operand));

    // A loaded pointer constrains the current cell only when it represents
    // one object and no intervening operation could have changed the load.
    if (operand->getInEdges().size() != 1)
        return;
    const auto* load = SVFUtil::dyn_cast<LoadStmt>(*operand->getInEdges().begin());
    if (!load)
        return;
    const AddressSet targets = getAddressSet(load->getRHSVar(), load->getICFGNode());
    const ObjVar* object = targets.isSingleton() ? objectAt(*targets.begin()) : nullptr;
    if (object && canStrongStore(targets, *object, incoming) &&
            isBackingLoadCurrent(*load, *object, predecessor))
        refine(memoryVariable(*object, incoming));
}

bool AbstractInterpretation::collectBranchRefinement(
    const IntraCFGEdge* edge, SVF::AbstractDomain& state)
{
    bool feasible = true;
    const SVFVar* cond = edge->getCondition();
    const ICFGNode* pred = edge->getSrcNode();
    const ICFGNode* succNode = edge->getDstNode();
    s64_t succ = edge->getSuccessorCondValue();

    // Some frontends leave synthetic branch conditions without a defining
    // SVF statement. Assertions are disabled in benchmark builds, so do not
    // dereference the empty edge set; there is simply no sound refinement to
    // collect in this case.
    if (cond->getInEdges().empty())
        return true;
    const SVFStmt* condDef = *cond->getInEdges().begin();

    const CmpStmt* cmpStmt = SVFUtil::dyn_cast<CmpStmt>(condDef);
    if (cmpStmt)
    {
        s32_t predicate = cmpStmt->getPredicate();
        if (const ValVar* operand = nullComparisonOperand(*cmpStmt))
        {
            collectNullRefinement(operand, (predicate == CmpStmt::ICMP_EQ) == (succ == 1),
                                  pred, static_cast<State&>(state));
        }
        else if (cmpStmt->getOpVarID(0) == PAGBase::NullPtr ||
                 cmpStmt->getOpVarID(1) == PAGBase::NullPtr)
        {
            // The interval refinement has no rule for this pointer comparison.
        }
        else
        {
            SVF::Interval opVal[2] = {getInterval(cmpStmt->getOpVar(0), pred),
                                      getInterval(cmpStmt->getOpVar(1), pred)
                                     };
            SVF::AddressSet opAddr[2] =
            {
                getAddressSet(cmpStmt->getOpVar(0), pred),
                getAddressSet(cmpStmt->getOpVar(1), pred)
            };

            if ((opVal[0].isBottom() || opVal[1].isBottom()) &&
                    (!opAddr[0].isBottom() || !opAddr[1].isBottom()))
            {
                // Pointer-valued cmp: branch feasibility only.
            }
            else
            {
                for (int i = 0; i < 2; i++)
                {
                    const int other = 1 - i;
                    const LoadStmt* load =
                        findBackingLoad(cmpStmt->getOpVar(i));

                    if (opVal[i].isSingleton())
                    {
                        // Example: in x < 5, operand 5 is not refined.
                    }
                    else if (!opVal[other].isSingleton())
                    {
                        // Match Original: refine a loaded value only against
                        // a fixed numerical bound, not another interval.
                    }
                    else if (!load)
                    {
                        // Example: cmp uses a computed temporary, not load p.
                    }
                    else
                    {
                        SVF::Interval narrowed = computeCmpConstraint(
                                                     predicate, succ, i == 0, opVal[i], opVal[other],
                                                     usesWideInteger(*cmpStmt->getOpVar(i)));

                        if (narrowed.isTop())
                        {
                            // != and unsupported predicates reach here.
                        }
                        else
                        {
                            const ICFGNode* loadIcfg = load->getICFGNode();
                            const SVF::AddressSet ptrVal =
                                getAddressSet(load->getRHSVar(), loadIcfg);
                            if (!ptrVal.isSingleton() || ptrVal.hasUnknownObject())
                            {
                                // Cannot map load p back to concrete ObjVars.
                            }
                            else
                            {
                                const ObjVar* object = objectAt(*ptrVal.begin());
                                if (object && !svfir->isNullOrBlkObj(object->getId()) &&
                                        isBackingLoadCurrent(*load, *object, pred))
                                {
                                    feasible &= recordBranchRefinement(
                                                    object->getId(), narrowed, state,
                                                    loadIcfg, succNode);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    else
        feasible &= collectSwitchRefinement(edge, state);
    return feasible;
}

bool AbstractInterpretation::recordBranchRefinement(
    NodeID objectId, const SVF::Interval& narrowed,
    SVF::AbstractDomain& abstractState, const ICFGNode* loadIcfg, const ICFGNode*)
{
    const auto* object = SVFUtil::dyn_cast<ObjVar>(svfir->getGNode(objectId));
    State& incoming = static_cast<State&>(abstractState);
    if (!object || incoming.isBottom())
        return true;
    const Variable content = memoryVariable(*object, incoming);
    if (!incoming.hasValue(content))
        return true;
    Interval value = incoming.interval(content);
    // Decision B prototype (-ae-absent-top): the refined cell is assigned as initialized, so a maybe-uninitialized
    // cell starts from Top, not only its initialized payload.
    // D-084 payload-only reads; I-011 (AE_I011=1) keeps the u-term (C2).
    static const bool initTrusted = [] { const char* e = std::getenv("AE_INIT_TRUSTED"); return e && std::string(e) == "1"; }() &&
                                    !i011::on();
    if (initTrusted && value.isBottom() && incoming.numericalMayBeUninitialized(content) && loadIcfg)
        std::fprintf(stderr, "AE_INIT_TRUSTED_BOTTOM_REFINE node=%u at=%s\n", loadIcfg->getId(),
                     loadIcfg->getSourceLoc().c_str());
    if (RelationalOptions::AbsentTop() && !initTrusted && incoming.numericalMayBeUninitialized(content) &&
            !environmentInitialized(*object))
    {
        // Skip only for a direct load of a must-written recursive local (Reviewer #4701).
        const SVFVar* pointer = nullptr;
        if (loadIcfg)
            for (const SVFStmt* stmt : loadIcfg->getSVFStmts())
                if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(stmt))
                    pointer = load->getRHSVar();
        if (!recursiveLocalMustWritten(*object, pointer, loadIcfg))
            value = Interval::top();
    }
    value.meetWith(narrowed);
    assignInterval(incoming, content, value);
    return !value.isBottom();
}

/**
 * Handle an ICFG node: execute statements on the current abstract state.
 * The node's pre-state must already be installed by
 * mergeStatesFromPredecessors, or by handleGlobalNode for the global node.
 */
void AbstractInterpretation::handleICFGNode(const ICFGNode* node)
{
    d074Visit(node);
    OvlAt ovlAt(node);
    struct TransferScope
    {
        const ICFGNode* saved;
        explicit TransferScope(const ICFGNode* node) : saved(transferNode()) { transferNode() = node; }
        ~TransferScope() { transferNode() = saved; }
    } transferScope(node);
    if (readcheck::on())
        readcheck::transferStarts(node);
    // Diagnostics (one thread): AE_TRACE_FIELD_BASE=<object id> names each node
    // whose handling created a field of that base; AE_TRACE_NODE=<node id>
    // logs every handling of that node, in order.
    static const char* traceBaseText = std::getenv("AE_TRACE_FIELD_BASE");
    static const char* traceNodeText = std::getenv("AE_TRACE_NODE");
    struct FieldTrace
    {
        const BaseObjVar* base = nullptr;
        const ICFGNode* node = nullptr;
        std::size_t before = 0;
        ~FieldTrace()
        {
            if (!base)
                return;
            const std::size_t after = PAG::getPAG()->getAllFieldsObjVars(base).count();
            if (after != before)
                std::fprintf(stderr, "AE_TRACE_FIELD base=%u fields=%zu->%zu at node %u %s\n", base->getId(), before,
                             after, node->getId(), node->getFun() ? node->getFun()->getName().c_str() : "-");
        }
    } fieldTrace;
    if (traceBaseText)
    {
        fieldTrace.base = svfir->getBaseObject(static_cast<NodeID>(std::strtoul(traceBaseText, nullptr, 10)));
        fieldTrace.node = node;
        fieldTrace.before = svfir->getAllFieldsObjVars(fieldTrace.base).count();
    }
    // AE_WATCH_INIT=<node>:<var> (diagnostic, one thread): names each handled
    // node that changes whether <var> may be uninitialized at <node>.
    static const char* watchText = std::getenv("AE_WATCH_INIT");
    struct WatchInit
    {
        AbstractInterpretation* self = nullptr;
        const ICFGNode* at = nullptr;
        const ICFGNode* node = nullptr;
        Variable variable{};
        int before = 0;
        int status() const
        {
            if (!self->hasAbsState(at))
                return 0;
            return self->state(at).numericalMayBeUninitialized(variable) ? 1 : 2;
        }
        ~WatchInit()
        {
            if (!self)
                return;
            const int after = status();
            if (after != before)
                std::fprintf(stderr, "AE_WATCH_INIT at=%u %d->%d by node %u kind=%d %s\n%s\n", at->getId(), before,
                             after, node->getId(), (int)node->getNodeKind(),
                             node->getFun() ? node->getFun()->getName().c_str() : "-", node->toString().c_str());
        }
    } watchInit;
    if (watchText)
    {
        const char* colon = std::strchr(watchText, ':');
        const auto* var = colon ? SVFUtil::dyn_cast<ValVar>(svfir->getGNode(
                                      static_cast<NodeID>(std::strtoul(colon + 1, nullptr, 10)))) : nullptr;
        if (var && adapter_.contains(*var))
        {
            watchInit.at = icfg->getICFGNode(static_cast<NodeID>(std::strtoul(watchText, nullptr, 10)));
            watchInit.node = node;
            watchInit.variable = adapter_.variable(*var);
            watchInit.self = this;
            watchInit.before = watchInit.status();
        }
    }
    // AE_DET_TRACE_FUN=<name> (with AE_DET_TRACE): every handling of a node of that function, with whether
    // the node has a state when handling starts and when it ends.
    static const char* detFun = std::getenv("AE_DET_TRACE_FUN");
    struct DetNodeTrace
    {
        AbstractInterpretation* self = nullptr;
        const ICFGNode* node = nullptr;
        ~DetNodeTrace()
        {
            if (!self)
                return;
            std::lock_guard<std::mutex> lock(detTraceMutex);
            std::fprintf(detTrace(), "N %u end=%d\n", node->getId(), self->hasAbsState(node) ? 1 : 0);
        }
    } detNodeTrace;
    if (detFun && detTrace() && node->getFun() && node->getFun()->getName() == detFun)
    {
        {
            std::lock_guard<std::mutex> lock(detTraceMutex);
            std::fprintf(detTrace(), "N %u start=%d kind=%d ctx=%zu\n", node->getId(), hasAbsState(node) ? 1 : 0,
                         static_cast<int>(node->getNodeKind()), callContext().size());
        }
        detNodeTrace.self = this;
        detNodeTrace.node = node;
    }
    if (traceNodeText && node->getId() == std::strtoul(traceNodeText, nullptr, 10))
    {
        std::string context;
        for (const CallICFGNode* call : callContext())
            context += " " + std::to_string(call ? call->getId() : 0);
        std::fprintf(stderr, "AE_TRACE_NODE %u ctx%s\n", node->getId(), context.c_str());
    }
    // Check reachability: pre-state must have been propagated by predecessors
    bool isFunEntry = SVFUtil::isa<FunEntryICFGNode>(node);
    if (!hasAbsState(node))
    {
        if (isFunEntry)
        {
            // Entry point with no callers: inherit from global node
            const ICFGNode* globalNode = icfg->getGlobalICFGNode();
            if (hasAbsState(globalNode))
            {
                copyAbstractState(globalNode, node);
            }
            else
            {
                resetAbstractState(node);
            }
        }
        else
        {
            return; // unreachable node
        }
    }

    CensusAt censusAt(node);
    beginAbstractState(node);
    preNoteNode(node);
    preCensusComputed(node);
    actHandled(node);

    __atomic_fetch_add(&stat->getBlockTrace(), 1, __ATOMIC_RELAXED);
    __atomic_fetch_add(&stat->getICFGNodeTrace(), 1, __ATOMIC_RELAXED);
    static const bool countVisits = std::getenv("AE_VISIT_COUNTS") != nullptr;
    if (countVisits)
    {
        VisitCounts& counts = visitCounts();
        std::unique_lock<std::mutex> lock(counts.mutex, std::defer_lock);
        if (pre::inPhase() && pre::threads() > 1)
            lock.lock();
        auto& entry = counts.nodes[node];
        if (entry.n++ == 0)
        {
            entry.id = node->getId();
            entry.fun = node->getFun() ? node->getFun()->getName() : std::string("<global>");
            entry.loc = node->getSourceLoc();
        }
    }

    for (const SVFStmt* stmt : node->getSVFStmts())
        handleSVFStatement(stmt);

    // AE_PROBE_FUN / AE_PROBE_OBJ (diagnostic): an object's content at the
    // entry and call nodes of a function.
    static const char* probeFun = std::getenv("AE_PROBE_FUN");
    static const char* probeObj = std::getenv("AE_PROBE_OBJ");
    if (probeFun && probeObj && node->getFun() && node->getFun()->getName() == probeFun &&
            (SVFUtil::isa<CallICFGNode>(node) || SVFUtil::isa<FunEntryICFGNode>(node) ||
             SVFUtil::isa<RetICFGNode>(node)))
        if (const auto* object = SVFUtil::dyn_cast<ObjVar>(svfir->getGNode(std::atoi(probeObj))))
            SVFUtil::errs() << "AE_PROBE node=" << node->getId() << " kind="
                            << (SVFUtil::isa<CallICFGNode>(node) ? "call" : SVFUtil::isa<RetICFGNode>(node) ? "ret" : "entry")
                            << " site=" << (callContext().empty() || !callContext().back() ? -1L : (long)callContext().back()->getId())
                            << " loc=" << node->getSourceLoc().substr(0, 60)
                            << " content=" << getAddressSet(object, node).toString().substr(0, 60) << '\n';

    // Overlays drop callee tables, so the reach-error query (ae.cpp reads the
    // final call-node state otherwise) is recorded on every visit instead.
    if (ovlOn() && RelationalOptions::ReachErrorQueries())
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
            if (const auto* callee = call->getCalledFunction())
            {
                const std::string& name = callee->getName();
                if (name == "reach_error" || name == "__VERIFIER_error" || name == "__assert_fail")
                {
                    QueryLedger::instance().visit(call, nullptr, "assert");
                    if (!getAbstractState(call).isBottom())
                        QueryLedger::instance().alarm(call, nullptr, "assert");
                }
            }

    // Handle call sites
    if (const CallICFGNode* callNode = SVFUtil::dyn_cast<CallICFGNode>(node))
    {
        handleCallSite(callNode);
    }
    else if (const RetICFGNode* retNode = SVFUtil::dyn_cast<RetICFGNode>(node))
        utils->applyExternalAliasOutputs(retNode);

    // Run detectors
    {
        CensusDetector censusDetector;
        for (auto& detector : detectors)
            detector->detect(node);
    }

    // Track this node as analyzed (for coverage statistics across all entry
    // points)
    allAnalyzedNodes.insert(node);
}

/// The nodes of a WTO component: its head, its nested cycles and their bodies.
static void componentNodes(const ICFGWTOComp* comp, std::vector<const ICFGNode*>& nodes)
{
    if (const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp))
    {
        nodes.push_back(single->getICFGNode());
        return;
    }
    const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(comp);
    nodes.push_back(cycle->head()->getICFGNode());
    for (const auto* child : cycle->getWTOComponents())
        componentNodes(child, nodes);
}

/**
 * Handle a function using worklist algorithm guided by WTO order.
 * All top-level WTO components are pushed into the worklist upfront,
 * so the traversal order is exactly the WTO order — each node is
 * visited once, and cycles are handled as whole components.
 */
namespace SVF
{
namespace dug
{
bool on();
void enter(NodeID node, bool visit);
void leave();
void activation(const FunObjVar* fun);
void cycleRun(NodeID head);
struct Scope
{
    bool active;
    Scope(NodeID node, bool visit) : active(on())
    {
        if (active)
            enter(node, visit);
    }
    ~Scope()
    {
        if (active)
            leave();
    }
};
} // namespace dug
} // namespace SVF

namespace
{
// AE_PRE_COMMON (diagnostic, one thread; D-073 table b): inclusive wall time of the activations of each function
// that has no per-activation frame (roots, recursive functions), outermost activation per function only.
struct CommonTimes
{
    std::mutex mutex;
    std::map<std::string, std::pair<double, std::uint64_t>> byFun;
    ~CommonTimes()
    {
        std::vector<std::pair<std::string, std::pair<double, std::uint64_t>>> rows(byFun.begin(), byFun.end());
        std::sort(rows.begin(), rows.end(), [](const auto& a, const auto& b) { return a.second.first > b.second.first; });
        for (const auto& [name, value] : rows)
            std::fprintf(stderr, "AE_PRE_COMMON_TIME fun=%s seconds=%.3f activations=%llu\n", name.c_str(),
                         value.first, (unsigned long long)value.second);
    }
};
CommonTimes& commonTimes()
{
    static CommonTimes times;
    return times;
}
// Outermost only: a frame-less activation nested in another (same recursive cycle or not) is not counted again.
thread_local unsigned commonOutermost = 0;
struct CommonTimer
{
    const FunObjVar* fun = nullptr;
    std::chrono::steady_clock::time_point start;
    explicit CommonTimer(const FunObjVar* f, bool shared)
    {
        static const bool on = std::getenv("AE_PRE_COMMON") != nullptr;
        if (!on || !shared || commonOutermost++ > 0)
        {
            if (on && shared)
                fun = nullptr;
            return;
        }
        fun = f;
        start = std::chrono::steady_clock::now();
    }
    ~CommonTimer()
    {
        static const bool on = std::getenv("AE_PRE_COMMON") != nullptr;
        if (!on)
            return;
        if (!fun)
            return;
        const double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        std::lock_guard<std::mutex> guard(commonTimes().mutex);
        auto& row = commonTimes().byFun[fun->getName()];
        row.first += seconds;
        ++row.second;
    }
};
struct CommonDepth
{
    const FunObjVar* fun;
    bool counted;
    CommonDepth(const FunObjVar* f, bool c) : fun(f), counted(c) {}
    ~CommonDepth()
    {
        if (counted)
            --commonOutermost;
    }
};
} // namespace

void AbstractInterpretation::handleFunction(const ICFGNode* funEntry, const CallICFGNode* caller)
{
    callContext().push_back(caller);
    OvlAt ovlAt(nullptr);
    const FunObjVar* fun = funEntry->getFun();
    static const bool commonOn = std::getenv("AE_PRE_COMMON") != nullptr;
    const bool commonShared = commonOn && caller && !ovlCallee(fun);
    CommonTimer commonTimer(fun, commonShared);
    CommonDepth commonDepthScope(fun, commonShared);
    if (dug::on())
        dug::activation(fun);
    if (std::FILE* trace = detTrace())
    {
        std::lock_guard<std::mutex> lock(detTraceMutex);
        std::fprintf(trace, "F %u %u %zu %s\n", funEntry->getId(), caller ? caller->getId() : 0u, callContext().size(), fun->getName().c_str());
    }
    if (activationCounts())
        ++activations()[fun->getName()];
    // The call rule's epochs, snapshots and records are shared tables written
    // without a lock (paper 2 runs with -ae-component-memo-call-rule=false).
    if (ComponentMemoEnabled() && ComponentMemoCallRule() && !ComponentMemoSkipInternalCalls() &&
            pre::inPhase() && pre::threads() > 1)
    {
        SVFUtil::errs() << "AE_PRE_THREADS: the memo call rule needs AE_PRE_THREADS=1 under the pre-scheduled runtime\n";
        std::abort();
    }
    aeLoopProfileActivation(fun);
    // Plain map: kept at one thread only, and read only with AE_C_SPLIT_LASTCTX=1
    // (under C split hits on shared-slot callees are refused at every thread count).
    if (entryCallerOnly() && pre::threads() <= 1 && !cSameRules())
        lastActivationContext_[fun] = callContext();
    CensusScope censusScope(fun, preCensusOn() && isRecursiveFun(fun), callContext());
    ActScope actScope(*this, fun, funEntry, caller == nullptr,
                      actEmptyOn() && isRecursiveFun(fun));
    if (summary::Journal::recording())
        summary::Journal::get().noteActivation(fun);
    // Exact-match activation memo (Boss #7315): an identical entry input skips the whole callee.
    std::optional<ExactProbe> exactProbe;
    if (caller && actScope.frame && exactMemoOn() && exactMemoTry(funEntry, actScope.frame, exactProbe))
    {
        ovlDigestNoteInput(actScope.frame, nullptr); // print-only (AE_PRE_DIGEST_BY_INPUT): a hit runs nothing
        callContext().pop_back();
        return;
    }
    ovlDigestNoteInput(actScope.frame, exactProbe ? &*exactProbe : nullptr); // print-only (AE_PRE_DIGEST_BY_INPUT)

    auto it = preAnalysis->getFuncToWTO().find(fun);
    assert(it != preAnalysis->getFuncToWTO().end() && "Missing WTO for function");

    static const char* traceFun = std::getenv("AE_TRACE_FUN");
    const bool tracing = traceFun && fun->getName() == traceFun;
    // The memo check's return slots (memoRetPhase): the cells at the return
    // sites of a recomputed component's calls before the recompute, by return
    // site, with the checked head; compared once the return site's own
    // component has run (one thread; not under empty overlays, where C aligns
    // the call phase itself).
    auto& retSlots = memoRetSlots_;
    const auto compareRetSlots = [&](const ICFGWTOComp* comp)
    {
        if (retSlots.empty())
            return;
        std::vector<const ICFGNode*> own;
        componentNodes(comp, own);
        for (const ICFGNode* node : own)
        {
            const auto slot = retSlots.find(node);
            if (slot == retSlots.end())
                continue;
            const auto trace = std::as_const(abstractTrace_).find(node);
            const auto defined = std::as_const(definedValues_).find(node);
            const bool hasTrace = trace != abstractTrace_.end(), hasDefined = defined != definedValues_.end();
            bool same = hasTrace == slot->second.trace.has_value() && hasDefined == slot->second.defined.has_value();
            bool grew = hasTrace && !slot->second.trace;
            if (same && hasTrace)
            {
                same = trace->second.isIdenticalTo(*slot->second.trace);
                grew |= trace->second.isSubsetOf(*slot->second.trace) != CheckResult::True;
            }
            if (same && hasDefined)
            {
                same = defined->second == *slot->second.defined;
                NodeBS extra = defined->second;
                extra.intersectWithComplement(*slot->second.defined);
                grew |= !extra.empty();
            }
            auto& counts = componentMemoChecks_[slot->second.head];
            ++counts.retCompared;
            counts.retChanged += !same;
            counts.uncovered += grew;
            if (memoChangedKeys())
                SVFUtil::errs() << "AE_MEMO_RET_SLOT head=" << slot->second.head->getId() << " ret="
                                << node->getId() << " same=" << same << " grew=" << grew << '\n';
            retSlots.erase(slot);
        }
    };
    const auto runComponent = [&](const ICFGWTOComp* comp)
    {
        bool inputInstalled = false;
        const bool covered = isInputCoveredByPreIteration(comp, inputInstalled);
        if (tracing)
        {
            const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp);
            const ICFGNode* h = single ? single->getICFGNode()
                                : SVFUtil::cast<ICFGCycleWTO>(comp)->head()->getICFGNode();
            SVFUtil::errs() << "AE_TRACE_COMP fun=" << traceFun << " head=" << h->getId()
                            << (covered ? " covered" : " ran") << " caller=" << (caller ? static_cast<long>(caller->getId()) : -1L)
                            << " has_state=" << (abstractTrace_.count(h) ? 1 : 0) << '\n';
        }
        const bool checking = covered && ComponentMemoCheckOption();
        if (!covered || checking)
        {
            const auto generation = checking ? summaryGeneration() : 0;
            auto& journal = summary::Journal::get();
            const auto* singleton = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp);
            const ICFGNode* head = singleton ? singleton->getICFGNode()
                                   : SVFUtil::cast<ICFGCycleWTO>(comp)->head()->getICFGNode();
            // Under empty overlays a hit would put back the memo run's tables:
            // compare the recomputed states with those (Felix, memo-shadow-empty).
            const auto expected = checking && actEmptyOn() ? actCheckSnapshot(comp) : ActCheckSnapshot{};
            // AE_MEMO_RET_PHASE: the return sites outside the component of
            // its calls, with their cells before the recompute.
            std::vector<const ICFGNode*> rets;
            if (checking && memoRetPhase() && !actEmptyOn())
            {
                std::vector<const ICFGNode*> own;
                componentNodes(comp, own);
                const Set<const ICFGNode*> inside(own.begin(), own.end());
                for (const ICFGNode* node : own)
                    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
                        if (!inside.count(call->getRetICFGNode()))
                            rets.push_back(call->getRetICFGNode());
                for (const ICFGNode* ret : rets)
                {
                    MemoRetSlot slot{head, std::nullopt, std::nullopt};
                    if (const auto t = std::as_const(abstractTrace_).find(ret); t != abstractTrace_.end())
                        slot.trace = t->second;
                    if (const auto d = std::as_const(definedValues_).find(ret); d != definedValues_.end())
                        slot.defined = d->second;
                    memoRetOverwritten_ += !retSlots.insert_or_assign(ret, std::move(slot)).second;
                }
            }
            if (checking)
                journal.push(true);
            {
                // AE_READ_CHECK: this run is one memo task (ReadCheck.h).
                readcheck::TaskScope task(head, readcheck::on() && ComponentMemoSkipInternalCalls() &&
                                                    componentHasInternalCall(comp));
                handleWTOComponent(comp, caller, inputInstalled);
            }
            componentMemo_.lastContexts.insert_or_assign(head, callContext());
            if (head == funEntry && singleton)
                noteEntryRun(fun, funEntry);
            if (ComponentMemoEnabled() && ComponentMemoCallRule() && !ComponentMemoSkipInternalCalls() &&
                    componentHasInternalCall(comp))
                memoCallRuleRecord(comp, head);
            if (!retSlots.empty())
                compareRetSlots(comp);
            actRan(head);
            ovlShadowRan(head);
            if (checking)
            {
                auto& counts = componentMemoChecks_[head];
                ++counts.hits;
                bool stateChanged = false, stateGrew = false;
                // Under overlays the journal's keys include nodes of callee
                // activations already committed to records; the outcome comes
                // from actCheckChanged below, so the per-table counts are skipped.
                if (!ovlOn())
                for (const auto& change : journal.changedCells())
                {
                    const std::string name = change.table;
                    counts.changedCells[name] += change.changed;
                    const bool stateTable = name == "trace" || name == "pack-values";
                    if (!rets.empty() && (name == "trace" || name == "defined"))
                        for (const auto& [id, grew] : change.rows)
                        {
                            // The return slots are compared after their own
                            // component (compareRetSlots).
                            const auto isRet = [id = id](const ICFGNode* ret) { return ret->getId() == id; };
                            if (std::any_of(rets.begin(), rets.end(), isRet))
                                continue;
                            stateChanged |= stateTable;
                            stateGrew |= grew;
                        }
                    else
                    {
                        stateChanged |= stateTable;
                        stateGrew |= change.grew != 0;
                    }
                    // AE_MEMO_CHANGED_KEYS: each changed cell, with where it
                    // lies: the component's own node (own), a return site of
                    // its calls (ret), a node of another function (callee),
                    // or another node of this function (local).
                    if (memoChangedKeys())
                    {
                        std::vector<const ICFGNode*> own;
                        componentNodes(comp, own);
                        for (const auto& [id, grew] : change.rows)
                        {
                            const bool nodeKey = name == "trace" || name == "defined" ||
                                                 name == "memory-support" || name == "memo-contexts";
                            const ICFGNode* at = nodeKey && icfg->hasGNode(static_cast<NodeID>(id))
                                                 ? icfg->getICFGNode(static_cast<NodeID>(id)) : nullptr;
                            const bool ownRet = at && std::find(rets.begin(), rets.end(), at) != rets.end();
                            const char* where = !at ? "-"
                                : std::find(own.begin(), own.end(), at) != own.end() ? "own"
                                : ownRet ? "ret"
                                : at->getFun() != fun ? "callee" : "local";
                            SVFUtil::errs() << "AE_MEMO_CHANGED head=" << head->getId() << " fun="
                                            << fun->getName() << " caller="
                                            << (caller ? static_cast<long>(caller->getId()) : -1L)
                                            << " table=" << name << " key=" << id << " grew=" << grew
                                            << " where=" << where << " key_fun="
                                            << (at && at->getFun() ? at->getFun()->getName() : std::string("-"))
                                            << '\n';
                        }
                    }
                }
                if (actEmptyOn())
                    std::tie(stateChanged, stateGrew) = actCheckChanged(head, expected, counts.changedCells);
                counts.narrower += stateChanged && !stateGrew;
                counts.uncovered += stateGrew;
                counts.outcomes += journal.outcomeChanged();
                counts.inventory += generation != summaryGeneration();
                journal.pop(false);
            }
        }
        else
        {
            actCovered(comp);
            preCensusCovered(comp);
            componentCovered(comp);
        }
    };
    if (pre::inPhase())
    {
        // The body's task DAG: each component after every earlier one whose
        // read or write set meets its own.
        const PreList& list = preList(fun);
        const ComponentContext base = callContext();
        const ActTask actTask = actTaskCapture();
        pre::run(list.dag, [&](std::uint32_t index)
        {
            ActTaskScope task(actTask);
            ContextScope scope(base);
            KeyScope keys(list.keyReads[index], list.keyAdds[index]);
            AccessScope access(list, index);
            pre::KindScope kindScope(SVFUtil::isa<ICFGCycleWTO>(list.comps[index]) ? 2 :
                                     SVFUtil::isa<CallICFGNode>(SVFUtil::cast<ICFGSingletonWTO>(list.comps[index])->getICFGNode()) ? 1 : 0);
            runComponent(list.comps[index]);
        });
    }
    else
    {
        // Push all top-level WTO components into the worklist in WTO order
        FIFOWorkList<const ICFGWTOComp*> worklist(it->second->getWTOComponents());
        while (!worklist.empty())
            runComponent(worklist.pop());
    }
    if (exactProbe)
        exactMemoStore(funEntry, actScope.frame, std::move(*exactProbe));
    callContext().pop_back();
}

std::optional<AbstractInterpretation::ComponentInput>
AbstractInterpretation::probeComponentInput(const ICFGNode* node, bool)
{
    std::optional<State> output;
    const auto previous = std::as_const(abstractTrace_).find(node);
    if (previous != abstractTrace_.end())
        output = previous->second;

    std::optional<NodeBS> previousDefinitions;
    const auto definition = std::as_const(definedValues_).find(node);
    if (definition != definedValues_.end())
        previousDefinitions = definition->second;

    std::optional<ComponentInput> input;
    if (mergeStatesFromPredecessors(node))
    {
        const auto current = std::as_const(definedValues_).find(node);
        input = ComponentInput{state(node),
                               current == definedValues_.end() ? NodeBS{} :
                               current->second, {}, current != definedValues_.end()};
    }

    if (previousDefinitions)
        definedValues_.insert_or_assign(node, std::move(*previousDefinitions));
    else
        definedValues_.erase(node);

    if (output)
        abstractTrace_.insert_or_assign(node, std::move(*output));
    else
        abstractTrace_.erase(node);
    return input;
}

void AbstractInterpretation::installComponentInput(const ICFGNode* node, ComponentInput input)
{
    abstractTrace_.insert_or_assign(node, std::move(input.state));
    if (input.hasDefinedValues)
        definedValues_.insert_or_assign(node, std::move(input.definedValues));
    else
        definedValues_.erase(node);
}

bool AbstractInterpretation::ComponentInput::coversRoutes(const ComponentInput& current) const
{
    if (routes.size() != current.routes.size())
        return false;
    auto previous = routes.begin();
    for (const auto& [id, input] : current.routes)
    {
        if (id != previous->first || input.support != previous->second.support ||
                input.state.isSubsetOf(previous->second.state) != CheckResult::True)
            return false;
        ++previous;
    }
    return true;
}

bool AbstractInterpretation::ComponentInput::coversRoutesLe(const ComponentInput& current) const
{
    for (const auto& [id, input] : current.routes)
    {
        const auto previous = routes.find(id);
        if (previous == routes.end() || input.state.isSubsetOf(previous->second.state) != CheckResult::True)
            return false;
    }
    return true;
}

bool AbstractInterpretation::componentMemoLe()
{
    // Decision A applies to the merged engine; C keeps its call-string memo (Room #4621: C modes have the skip off).
    return ComponentMemoLe() && !entryCallerOnly();
}

summary::Cache::Key AbstractInterpretation::memoKey(const ICFGNode* head) const
{
    static const summary::Cache::Context noContext;
    // C: the per-task call string (callContext); decision A is off under C (componentMemoLe).
    return summary::Cache::Key{head, componentMemoLe() ? noContext
                                      : const_cast<AbstractInterpretation*>(this)->callContext()};
}

bool AbstractInterpretation::hasOutsideCalleeCaller(
    const ICFGNode* node, const Set<const ICFGNode*>& inside) const
{
    const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
    if (!call || SVFUtil::isExtCall(call->getCalledFunction()))
        return false;
    const auto sharedEntry = [&](const FunObjVar* fun)
    {
        const auto* entry = icfg->getFunEntryICFGNode(fun);
        for (const auto* edge : entry->getInEdges())
            if (SVFUtil::isa<CallCFGEdge>(edge) && !inside.count(edge->getSrcNode()))
                return true;
        return false;
    };
    if (const auto* callee = call->getCalledFunction())
        return sharedEntry(callee);
    if (callGraph->hasIndCSCallees(call))
        for (const auto* callee : callGraph->getIndCSCallees(call))
            if (!callee->isDeclaration() && sharedEntry(callee))
                return true;
    return false;
}

bool AbstractInterpretation::componentHasInternalCall(const ICFGWTOComp* comp)
{
    std::vector<const ICFGWTOComp*> pending{comp};
    while (!pending.empty())
    {
        const ICFGWTOComp* next = pending.back();
        pending.pop_back();
        if (const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(next))
        {
            const auto* call = SVFUtil::dyn_cast<CallICFGNode>(single->getICFGNode());
            if (call && !isExtCall(call))
                return true;
            continue;
        }
        const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(next);
        pending.push_back(cycle->head());
        for (const auto* child : cycle->getWTOComponents())
            pending.push_back(child);
    }
    return false;
}

bool AbstractInterpretation::isInputCoveredByPreIteration(const ICFGWTOComp* comp,
                                                         bool& inputInstalled)
{
    if (!ComponentMemoEnabled())
        return false;

    const auto* singleton = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp);
    const ICFGNode* head = singleton ? singleton->getICFGNode()
                           : SVFUtil::cast<ICFGCycleWTO>(comp)->head()->getICFGNode();
    Set<const ICFGNode*> visited{head};
    std::vector<const ICFGNode*> body;
    if (!singleton)
    {
        std::vector<const ICFGWTOComp*> pending{comp};
        while (!pending.empty())
        {
            const ICFGWTOComp* next = pending.back();
            pending.pop_back();
            const auto* bodyNode = SVFUtil::dyn_cast<ICFGSingletonWTO>(next);
            const ICFGNode* node = nullptr;
            if (bodyNode)
                node = bodyNode->getICFGNode();
            else
            {
                const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(next);
                node = cycle->head()->getICFGNode();
                for (const auto* child : cycle->getWTOComponents())
                    pending.push_back(child);
            }
            if (visited.insert(node).second)
                body.push_back(node);
        }
    }
    if (ComponentMemoSkipSharedCalls())
        for (const auto* node : visited)
            if (hasOutsideCalleeCaller(node, visited))
                return false;
    if (ComponentMemoSkipInternalCalls() && componentHasInternalCall(comp))
        return false;
    // Rule (ii): a closure that holds a recursive function never hits; the
    // record and the epochs are compared after every other test below.
    const bool callRule = ComponentMemoCallRule() && !ComponentMemoSkipInternalCalls() &&
                          componentHasInternalCall(comp);
    const bool le = componentMemoLe();
    const bool exactInput = !le && ComponentMemoExactLoadInputs() &&
        std::any_of(visited.begin(), visited.end(), [](const ICFGNode* node)
    {
        // Include models and their stub-function detector reads without
        // keeping a second list of which externals inspect memory.
        if (SVFUtil::isa<CallICFGNode>(node))
            return true;
        const auto& statements = node->getSVFStmts();
        return std::any_of(statements.begin(), statements.end(), [](const SVFStmt* statement)
        {
            return SVFUtil::isa<LoadStmt>(statement);
        });
    });
    // Re-entering a cycle reads its old body and pack states. Equality of
    // entry and outside routes alone does not cover that warm start.
    if (exactInput && !singleton)
        return false;

    const summary::Cache::Key key = memoKey(head);
    const auto memoStart = MemoClock::now();
    struct TotalTimer
    {
        MemoClock::time_point start;
        ~TotalTimer() { if (memoTimingOn) { memoTiming().total += memoSince(start); ++memoTiming().checks; } }
    } totalTimer{memoStart};
    // Overlay heads keep their memo inputs in the activation frames (step 2):
    // the previous activation from this call site supplies the input.
    const bool overlayHead = ovlHead(head);
    auto input = probeComponentInput(head, exactInput);
    if (memoTimingOn)
        memoTiming().probe += memoSince(memoStart);
    if (!input)
    {
        // A relational probe can reject a new pack input before returning
        // its Box input. The next execution supersedes the old Box key too.
        if (exactInput && !overlayHead)
        {
            std::lock_guard<std::mutex> guard(componentMemoMutex());
            componentMemo_.inputs.erase(key);
        }
        return false;
    }

    // Keep the merged flow state separate from the enriched memoization key.
    std::optional<State> mergedState;
    if (Options::AESparsity() == AESparsity::Sparse)
        mergedState = input->state;
    // Decision A (Room #4614, #4618 notes 1-2): the inside set is the component plus every node of the
    // functions it can call; scalar inputs are operands defined outside it, routes are those entering it.
    Set<const ICFGNode*> inside = visited;
    if (le && componentHasInternalCall(comp))
        for (const ICFGNode* node : memoCallClosure(comp).nodes)
            inside.insert(node);
    // A member pointer: decision A runs at one thread only (it is off under C, refused above one thread).
    if (le)
        memoScalarInside_ = &inside;
    auto phase = MemoClock::now();
    CensusKey censusKey;
    cKeyBegin(comp);
    {
        CensusAt censusAt(head);
        collectComponentScalarInputs(head, input->state);
    }
    for (const auto* node : body)
    {
        CensusAt censusAt(node);
        collectComponentScalarInputs(node, input->state);
    }
    cKeyInside_.clear();
    if (memoTimingOn)
    {
        memoTiming().scalars += memoSince(phase);
        memoTiming().insideNodes += inside.size();
        phase = MemoClock::now();
    }
    if (le ? inside.size() > 1 : !singleton && ComponentMemoRoutesOption())
        for (const auto* node : le ? inside : visited)
            if (node != head)
                collectComponentRouteInputs(node, le ? inside : visited, input->routes);
    if (le)
        memoScalarInside_ = nullptr;
    if (memoTimingOn)
    {
        memoTiming().routes += memoSince(phase);
        memoTiming().routeSources += input->routes.size();
        phase = MemoClock::now();
    }
    if (exactInput || input->state.hasWalkMarkers() ||
            std::any_of(input->routes.begin(), input->routes.end(),
                        [](const auto& route) { return route.second.state.hasWalkMarkers(); }))
        input->layoutGeneration = summaryGeneration();
    // Decision A: the detector's GEP offset revision only matters to a component with a GEP of its own
    // (conservative form of "its own GEPs": any offset change anywhere still misses such a component).
    const bool ownGep = !le || std::any_of(inside.begin(), inside.end(), [](const ICFGNode* node)
    {
        const auto& statements = node->getSVFStmts();
        return std::any_of(statements.begin(), statements.end(),
                           [](const SVFStmt* statement) { return SVFUtil::isa<GepStmt>(statement); });
    });
    if (ComponentMemoGEPOffsets() && ownGep)
        for (const auto& detector : detectors)
            if (const auto* overflow = SVFUtil::dyn_cast<BufOverflowDetector>(detector.get()))
                input->gepOffsetRevision = overflow->gepOffsetRevision();
    // Root and recursive heads share the map; tasks of one DAG insert other
    // heads' keys at once (a key's own entry is touched by one task at a time).
    const ComponentInput* prior = nullptr;
    if (overlayHead)
        prior = ovlMemoPrev(head);
    else
    {
        std::lock_guard<std::mutex> guard(componentMemoMutex());
        const auto previous = std::as_const(componentMemo_.inputs).find(key);
        prior = previous != componentMemo_.inputs.end() ? &previous->second : nullptr;
    }
    const auto& lastContexts = std::as_const(componentMemo_.lastContexts);
    // AE_NO_MEMO (experiment): never reuse a component run, so every check runs.
    static const bool noMemo = std::getenv("AE_NO_MEMO") != nullptr;
    // AE_NO_MEMO_HEADS=<id,id,...> (experiment): no hits for these component heads.
    static const std::set<NodeID> noMemoHeads = []
    {
        std::set<NodeID> heads;
        if (const char* text = std::getenv("AE_NO_MEMO_HEADS"))
            for (const char* p = text; *p;)
            {
                char* end = nullptr;
                const unsigned long id = std::strtoul(p, &end, 10);
                if (end == p)
                    break;
                heads.insert(static_cast<NodeID>(id));
                p = *end ? end + 1 : end;
            }
        return heads;
    }();
    // Decision A (-ae-component-memo-le, off under C): lastContexts only says the stored outputs are still this
    // component's last run (invalidate-returns erases it); no call-string, definedValues or memorySupport equality.
    // actHitUsable comes last: it refuses hits that put-back cannot serve
    // under empty overlays, before any put-back or lastContexts write.
    // AE_DET_STRICT (Boss #7819): identical inputs only. A hit on a strictly contained input puts back a result
    // computed for a larger input, and whether the previous activation left one depends on whether the
    // activation memo served it, which can depend on timing; an identical-input hit equals a recompute.
    const bool identicalOnly = exactInput || detStrict();
    bool covered = !noMemo && !noMemoHeads.count(head->getId()) &&
            prior != nullptr &&
            (overlayHead ? ovlHitPossible(head)
             : lastContexts.find(head) != lastContexts.end() && (le || lastContexts.at(head) == callContext())) &&
            (le || (input->hasDefinedValues == prior->hasDefinedValues &&
                    input->definedValues == prior->definedValues &&
                    input->memorySupport == prior->memorySupport)) &&
            input->gepOffsetRevision == prior->gepOffsetRevision &&
            input->layoutGeneration == prior->layoutGeneration &&
            (identicalOnly ? input->state.isIdenticalTo(prior->state) :
                             input->state.isSubsetOf(prior->state) == CheckResult::True) &&
            (identicalOnly ? prior->routes == input->routes :
             le ? prior->coversRoutesLe(*input) : prior->coversRoutes(*input)) &&
            !memoSharedCalleeMiss(comp, head) && actHitUsable(comp, head);
    // Rule (ii) after every other test, so it sees only hits the key allows;
    // a refusal runs the component as an ordinary miss.
    if (covered && callRule && memoCallRuleMiss(comp, head))
        covered = false;
    if (memoTimingOn)
    {
        memoTiming().compare += memoSince(phase);
        memoTiming().hits += covered;
    }
    // AE_MEMO_COUNTER_MISSES (diagnostic, Reviewer #2990 item 1): probes that
    // missed only because the global layout generation or GEP-offset
    // revision moved since the prior run. Under threads these counters depend
    // on other tasks' growth, so these misses are where timing decides.
    // AE_MEMO_HEAD_HITS adds per-head hit and miss counts, so the hit sets of
    // two runs (one thread in WTO order, 16 threads) can be compared head by
    // head in both directions (Reviewer #3017).
    static const bool counterMisses = std::getenv("AE_MEMO_COUNTER_MISSES") != nullptr ||
                                      std::getenv("AE_MEMO_HEAD_HITS") != nullptr;
    bool counterOnly = false;
    if (counterMisses && !covered && prior != nullptr && !noMemo &&
            (input->gepOffsetRevision != prior->gepOffsetRevision ||
             input->layoutGeneration != prior->layoutGeneration) &&
            input->hasDefinedValues == prior->hasDefinedValues &&
            input->definedValues == prior->definedValues &&
            input->memorySupport == prior->memorySupport &&
            (exactInput ? input->state.isIdenticalTo(prior->state) :
                          input->state.isSubsetOf(prior->state) == CheckResult::True) &&
            (exactInput ? prior->routes == input->routes : prior->coversRoutes(*input)))
    {
        counterOnly = true;
        memoCounterMiss(input->gepOffsetRevision != prior->gepOffsetRevision,
                        input->layoutGeneration != prior->layoutGeneration);
    }
    if (counterMisses)
        memoHeadProbe(head->getId(), covered, counterOnly);
    // AE_MEMO_SUBSET_COUNT (print-only, Boss #7758 Lemma M): component hits whose input is contained in the prior
    // input without being identical to it (they put back a run made from a larger input), inside activations
    // (overlay heads) and outside them.
    static const bool subsetCount = std::getenv("AE_MEMO_SUBSET_COUNT") != nullptr;
    if (subsetCount && covered)
    {
        static struct SubsetCounts
        {
            std::atomic<std::uint64_t> hits[2]{}, strict[2]{};
            ~SubsetCounts()
            {
                std::fprintf(stderr, "AE_MEMO_SUBSET_COUNT overlay_hits=%llu overlay_strict=%llu root_hits=%llu "
                             "root_strict=%llu\n", (unsigned long long)hits[1].load(),
                             (unsigned long long)strict[1].load(), (unsigned long long)hits[0].load(),
                             (unsigned long long)strict[0].load());
            }
        } counts;
        const bool identical = input->state.isIdenticalTo(prior->state) && prior->routes == input->routes;
        ++counts.hits[overlayHead ? 1 : 0];
        if (!identical)
        {
            ++counts.strict[overlayHead ? 1 : 0];
            // AE_MEMO_SUBSET_COUNT=2: one line per strict hit, saying which part of the input is smaller.
            if (std::string(std::getenv("AE_MEMO_SUBSET_COUNT")) == "2")
                std::fprintf(stderr, "AE_MEMO_SUBSET_HIT head=%u fun=%s overlay=%d state_same=%d routes_same=%d "
                             "routes=%zu exact_input=%d\n", head->getId(), head->getFun()->getName().c_str(),
                             overlayHead ? 1 : 0, input->state.isIdenticalTo(prior->state) ? 1 : 0,
                             prior->routes == input->routes ? 1 : 0, input->routes.size(), exactInput ? 1 : 0);
        }
    }
    if (covered)
    {
        // Verification keeps the fresh output. Associate it with the input
        // that produced it, just as an ordinary miss does.
        if (ComponentMemoCheckOption())
        {
            if (overlayHead)
                ovlMemoStore(head, std::move(*input));
            else
            {
                std::lock_guard<std::mutex> guard(componentMemoMutex());
                componentMemo_.inputs.insert_or_assign(key, std::move(*input));
            }
        }
        return true;
    }
    if (mergedState)
    {
        installComponentInput(head, ComponentInput{std::move(*mergedState), input->definedValues,
                                                  input->memorySupport, input->hasDefinedValues});
        inputInstalled = true;
    }
    if (overlayHead)
        ovlMemoStore(head, std::move(*input));
    else
    {
        std::lock_guard<std::mutex> guard(componentMemoMutex());
        componentMemo_.inputs.insert_or_assign(key, std::move(*input));
    }
    return false;
}

const AbstractInterpretation::CallClosure& AbstractInterpretation::memoCallClosure(const ICFGWTOComp* comp)
{
    const auto found = callClosures_.find(comp);
    if (found != callClosures_.end())
        return found->second;
    // Direct callees and Andersen's indirect targets, transitively; only
    // functions with a WTO (defined functions) take part.
    const auto& wtos = preAnalysis->getFuncToWTO();
    std::set<const FunObjVar*> reach;
    std::vector<const FunObjVar*> pending;
    std::vector<const ICFGNode*> closureNodes;
    const auto calls = [&](const ICFGNode* node)
    {
        const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
        if (!call)
            return;
        const auto add = [&](const FunObjVar* fun)
        {
            if (fun && wtos.find(fun) != wtos.end() && reach.insert(fun).second)
                pending.push_back(fun);
        };
        if (const FunObjVar* callee = call->getCalledFunction())
            add(callee);
        else if (callGraph->hasIndCSCallees(call))
            for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
                add(callee);
    };
    std::vector<const ICFGNode*> own;
    componentNodes(comp, own);
    for (const ICFGNode* node : own)
        calls(node);
    while (!pending.empty())
    {
        const FunObjVar* fun = pending.back();
        pending.pop_back();
        std::vector<const ICFGNode*> body;
        for (const ICFGWTOComp* top : wtos.find(fun)->second->getWTOComponents())
            componentNodes(top, body);
        for (const ICFGNode* node : body)
            calls(node);
        closureNodes.insert(closureNodes.end(), body.begin(), body.end());
    }
    CallClosure closure;
    closure.functions.assign(reach.begin(), reach.end());
    closure.nodes = std::move(closureNodes);
    // Order by id so records do not depend on pointer order.
    std::sort(closure.functions.begin(), closure.functions.end(),
              [](const FunObjVar* a, const FunObjVar* b) { return a->getId() < b->getId(); });
    closure.recursive = std::any_of(closure.functions.begin(), closure.functions.end(),
                                    [this](const FunObjVar* fun) { return isRecursiveFun(fun); });
    return callClosures_.emplace(comp, std::move(closure)).first->second;
}

std::optional<AbstractInterpretation::ComponentInput> AbstractInterpretation::memoEntryInput(const ICFGNode* entry)
{
    // The merged entry input an activation would start from. The memo key's
    // extra scalar reads (the actuals at every call site) are left out: they
    // reach the callee only through this merge.
    return probeComponentInput(entry, true);
}

bool AbstractInterpretation::entryOutputSame(const ICFGNode* entry)
{
    auto& snapshot = entrySnapshots_[entry];
    const auto trace = std::as_const(abstractTrace_).find(entry);
    const auto defined = std::as_const(definedValues_).find(entry);
    const bool hasTrace = trace != abstractTrace_.end(), hasDefined = defined != definedValues_.end();
    bool same = hasTrace == snapshot.trace.has_value() && hasDefined == snapshot.defined.has_value() &&
                (!hasTrace || trace->second.isIdenticalTo(*snapshot.trace)) &&
                (!hasDefined || defined->second == *snapshot.defined);
    if (!same)
    {
        snapshot.trace = hasTrace ? std::optional<State>(trace->second) : std::nullopt;
        snapshot.defined = hasDefined ? std::optional<NodeBS>(defined->second) : std::nullopt;
    }
    return same;
}

void AbstractInterpretation::noteEntryRun(const FunObjVar* fun, const ICFGNode* entry)
{
    const bool rule = ComponentMemoEnabled() && ComponentMemoCallRule();
    // The loop-skip guard counts entry changes with the memo off too.
    const bool loopGuard = Options::LoopSkipRepeat() || Options::LoopSkipCheck();
    if (!rule && !loopGuard)
        return;
    entryRunsNoted_.fetch_add(1, std::memory_order_relaxed);
    // The pre-scheduled runtime (Boss #3481, Reviewer #3477 item 1): the entry
    // snapshots and the rule's timer are shared tables, so every entry run
    // counts as a change, with no snapshot. This only refuses more loop skips.
    // The call rule is off there above one thread (handleFunction aborts).
    // Under C the one-thread baseline uses the same rule (Boss #4174).
    if ((pre::inPhase() || cSameRules()) && !rule)
    {
        entryChanges_.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    const auto start = std::chrono::steady_clock::now();
    if (rule)
        ++callrule::entryRuns;
    if (!entryOutputSame(entry))
    {
        entryChanges_.fetch_add(1, std::memory_order_relaxed);
        if (rule)
        {
            ++entryEpochs_[fun];
            ++callrule::epochMoves;
        }
    }
    callrule::ruleSeconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
}

void AbstractInterpretation::memoCallRuleRecord(const ICFGWTOComp* comp, const ICFGNode* head)
{
    const auto start = std::chrono::steady_clock::now();
    const CallClosure& closure = memoCallClosure(comp);
    const summary::Cache::Key key = memoKey(head);
    auto& epochs = callRuleRecords_[key];
    epochs.clear();
    for (const FunObjVar* fun : closure.functions)
    {
        const auto found = entryEpochs_.find(fun);
        epochs.push_back(found == entryEpochs_.end() ? 0 : found->second);
    }
    if (memoCallRuleProbe() && memoEntryProbeSafe() && !closure.recursive)
    {
        auto& probes = callRuleProbes_[key];
        probes.clear();
        for (const FunObjVar* fun : closure.functions)
            probes.push_back(memoEntryInput(icfg->getFunEntryICFGNode(fun)));
    }
    callrule::ruleSeconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
}

bool AbstractInterpretation::memoCallRuleMiss(const ICFGWTOComp* comp, const ICFGNode* head)
{
    const auto start = std::chrono::steady_clock::now();
    const auto finish = [&](bool miss)
    {
        callrule::refused += miss;
        callrule::ruleSeconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        return miss;
    };
    ++callrule::candidates;
    const CallClosure& closure = memoCallClosure(comp);
    callrule::closureFunctions += closure.functions.size();
    if (closure.recursive)
    {
        ++callrule::recursive;
        return finish(true);
    }
    const summary::Cache::Key key = memoKey(head);
    const auto record = callRuleRecords_.find(key);
    if (record == callRuleRecords_.end() || record->second.size() != closure.functions.size())
    {
        ++callrule::noRecord;
        return finish(true);
    }
    for (std::size_t i = 0; i < closure.functions.size(); ++i)
    {
        const auto found = entryEpochs_.find(closure.functions[i]);
        if ((found == entryEpochs_.end() ? 0 : found->second) != record->second[i])
            return finish(true);
    }
    // The epochs allow the hit. The direct probe checks them: every closure
    // entry must give the input recorded after the component's last run.
    if (memoCallRuleProbe() && memoEntryProbeSafe())
    {
        const auto probes = callRuleProbes_.find(key);
        if (probes != callRuleProbes_.end())
            for (std::size_t i = 0; i < closure.functions.size(); ++i)
            {
                const auto now = memoEntryInput(icfg->getFunEntryICFGNode(closure.functions[i]));
                const auto& then = probes->second[i];
                ++callrule::probeChecks;
                const bool same = now.has_value() == then.has_value() &&
                                  (!now || ComponentInputEqual{}(*now, *then));
                if (!same)
                {
                    // A narrower entry input is the entry's own containment
                    // hit (its tables stay wider, H6); a wider one would be
                    // a growth the epochs missed.
                    const bool grew = now.has_value() != then.has_value() ||
                        (now && (now->state.isSubsetOf(then->state) != CheckResult::True ||
                                 now->hasDefinedValues != then->hasDefinedValues ||
                                 now->definedValues != then->definedValues ||
                                 now->memorySupport != then->memorySupport ||
                                 !then->coversRoutes(*now)));
                    ++callrule::probeDisagree;
                    callrule::probeGrew += grew;
                    SVFUtil::errs() << "AE_MEMO_CALL_RULE_DISAGREE head=" << head->getId() << " callee="
                                    << closure.functions[i]->getName() << " grew=" << grew << '\n';
                }
            }
    }
    return finish(false);
}

void AbstractInterpretation::handleWTOComponent(const ICFGWTOComp* comp,
        const CallICFGNode* caller, bool inputInstalled)
{
    if (const ICFGSingletonWTO* singleton = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp))
    {
        const ICFGNode* node = singleton->getICFGNode();
        dug::Scope dugScope(node->getId(), true);
        if (inputInstalled || mergeStatesFromPredecessors(node))
        {
            handleICFGNode(node);
        }
    }
    else if (const ICFGCycleWTO* cycle = SVFUtil::dyn_cast<ICFGCycleWTO>(comp))
    {
        // AE_PRE_DUG: the loop machinery (widening, snapshots) and the head's passes count at the head.
        dug::Scope dugScope(cycle->head()->getICFGNode()->getId(), false);
        if (dug::on())
            dug::cycleRun(cycle->head()->getICFGNode()->getId());
        if (inputInstalled || d074Cycles_.count(cycle) || mergeStatesFromPredecessors(cycle->head()->getICFGNode()))
        {
            static const char* watch = std::getenv("AE_DET_WATCH");
            if (watch && detTrace())
            {
                std::lock_guard<std::mutex> lock(detTraceMutex);
                std::fprintf(detTrace(), "R head=%u fun=%s ctx=%zu\n", cycle->head()->getICFGNode()->getId(),
                             cycle->head()->getICFGNode()->getFun()->getName().c_str(), callContext().size());
            }
            handleLoopOrRecursion(cycle, caller);
        }
        else if (const char* watch = std::getenv("AE_DET_WATCH"); watch && detTrace())
        {
            // AE_DET_WATCH=<node id>: name each skipped cycle (head without a state) that contains the node,
            // and whether the node has a state at the time.
            const NodeID target = static_cast<NodeID>(std::strtoul(watch, nullptr, 10));
            std::function<bool(const ICFGWTOComp*)> contains = [&](const ICFGWTOComp* c)
            {
                if (const auto* one = SVFUtil::dyn_cast<ICFGSingletonWTO>(c))
                    return one->getICFGNode()->getId() == target;
                const auto* cyc = SVFUtil::cast<ICFGCycleWTO>(c);
                if (cyc->head()->getICFGNode()->getId() == target)
                    return true;
                for (const ICFGWTOComp* sub : cyc->getWTOComponents())
                    if (contains(sub))
                        return true;
                return false;
            };
            if (contains(cycle))
            {
                std::lock_guard<std::mutex> lock(detTraceMutex);
                std::fprintf(detTrace(), "S head=%u fun=%s ctx=%zu watched_state=%d\n",
                             cycle->head()->getICFGNode()->getId(),
                             cycle->head()->getICFGNode()->getFun()->getName().c_str(), callContext().size(),
                             hasAbsState(icfg->getICFGNode(target)) ? 1 : 0);
            }
        }
    }
}

void AbstractInterpretation::depPrepare()
{
    if (!RelationalOptions::DepOrder())
        return;
    const auto refuse = [](const char* why)
    {
        SVFUtil::errs() << "-ae-dep-order: " << why << '\n';
        std::exit(2);
    };
    if (Options::AESparsity() != AESparsity::Sparse || RelationalOptions::Enabled())
        refuse("full-sparse Box only (-ae-sparsity=sparse without a relational domain)");
    if (RelationalOptions::WalkMarkers())
        refuse("needs -ae-walk-markers=false (D-067)");
    if (!RelationalOptions::AbsentTop())
        refuse("refuses -ae-absent-top=false (D-068)");
    // scatterCycleValues writes a cycle value back to its definition site.
    // With -ae-widen-loop-values (default) that site is a cycle value's own
    // definition, inside the cycle task's write set; the other branch writes
    // values defined outside the cycle, which no task declares (Boss #6413 b).
    if (!RelationalOptions::WidenLoopValues())
        refuse("refuses -ae-widen-loop-values=false (undeclared scatter writes)");
    // Field names are created at run time and whole-object operations
    // enumerate the names that exist; D-070 removes that order effect. Until
    // then the engine runs only field-insensitive, as every paper run does
    // (Boss #6440).
    if (Options::MaxFieldLimit() != 0)
        refuse("needs -field-limit=0 until D-070 (field names created at run time)");
    // Boss #6449: every object and its static memory cell are registered now,
    // so neither table grows during the analysis (pre::tablesFrozen).
    std::size_t registered = 0;
    for (const auto& item : *svfir)
        if (const auto* object = SVFUtil::dyn_cast<ObjVar>(item.second))
        {
            (void)locationOf(object);
            (void)staticMemoryCell(*object);
            ++registered;
        }
    pre::tablesFrozen = true;
    SVFUtil::errs() << "AE_DEP_REGISTERED objects=" << registered
                    << " layout=" << adapter_.memoryLayout().cells().size() << '\n';
    depCtl_ = std::make_unique<DepControl>();
    depCtl_->build(*icfg);
    depDual_ = std::getenv("AE_DEP_STRICT") != nullptr;
    SVFUtil::errs() << "AE_DEP_CONTROL blocks=" << depCtl_->blocks() << " cd_edges=" << depCtl_->cdEdges()
                    << " fake_exits=" << depCtl_->fakeExits() << " missing_edges=" << depCtl_->missingEdges()
                    << " dual=" << depDual_ << '\n';
}

bool AbstractInterpretation::depReached(const ICFGNode* node)
{
    if (const ICFGNode* first = depCtl_->entryOf(node))
        return hasAbsState(first);
    const DepControl::Parents* parents = depCtl_->parents(node);
    // AE_DEP_TRACE_FUN=<function> (diagnostic, print only): each block-first decision in that function.
    static const char* traceFun = std::getenv("AE_DEP_TRACE_FUN");
    if (traceFun && node->getFun() && node->getFun()->getName() == traceFun)
    {
        std::string line = "AE_DEP_TRACE node=" + std::to_string(node->getId());
        if (!parents)
            line += " parents=none";
        else
        {
            line += " fromEntry=" + std::to_string(parents->fromEntry) + " entryReached=" +
                    std::to_string(hasAbsState(icfg->getFunEntryICFGNode(node->getFun())));
            for (const IntraCFGEdge* edge : parents->edges)
                line += " edge=" + std::to_string(edge->getSrcNode()->getId()) + "->" +
                        std::to_string(edge->getDstNode()->getId()) + ":" + std::to_string(depEdgeLive(edge));
        }
        SVFUtil::errs() << line << " | " << node->toString().substr(0, 100) << '\n';
    }
    if (!parents)
        return false;
    if (parents->fromEntry && hasAbsState(icfg->getFunEntryICFGNode(node->getFun())))
        return true;
    // AE_WPO_A (c′): an edge whose branch comes later in a loop is read from the bit its loop head stored.
    const auto back = wpoBackEdges_.find(node);
    for (const IntraCFGEdge* edge : parents->edges)
    {
        const ICFGNode* carrier = nullptr;
        if (back != wpoBackEdges_.end())
            for (const auto& [carried, head] : back->second)
                if (carried == edge)
                    carrier = head;
        if (carrier ? wpoBit(edge, carrier) : depEdgeLive(edge))
            return true;
    }
    return false;
}

bool AbstractInterpretation::depEdgeLive(const IntraCFGEdge* edge)
{
    const ICFGNode* branch = edge->getSrcNode();
    if (!hasAbsState(branch) || state(branch).isBottom())
        return false;
    return !edge->getCondition() || isBranchEdgeFeasibleAt(edge, branch);
}

void AbstractInterpretation::depCompareLifetime(const State& routed, SVF::Location location,
        const ICFGNode* node) const
{
    const State* chain = routed.chainShadow();
    if (!chain || location.isNull() || !chain->lifetimes().mayBeFreed(location) ||
            routed.lifetimes().mayBeFreed(location))
        return;
    SVFUtil::errs() << "AE_DEP_DUAL node=" << (node ? (long long)node->getId() : -1LL) << " base="
                    << svfir->getBaseObject(adapter_.object(location).getId())->getId() << " object="
                    << adapter_.object(location).getId() << " kind=lifetime: the chain has it may-freed, the routes "
                    << "do not" << (node ? " at " + node->toString().substr(0, 160) : std::string()) << '\n';
    std::abort();
}

void AbstractInterpretation::depCompareSize(const State& routed, std::uint32_t base, const ICFGNode* node) const
{
    const State* chain = routed.chainShadow();
    if (!chain)
        return;
    const Interval* expected = chain->allocationSize(base);
    const Interval* got = routed.allocationSize(base);
    static std::atomic<std::uint64_t> stronger{0};
    if (!expected)
    {
        if (got && stronger.fetch_add(1) < 20)
            SVFUtil::errs() << "AE_DEP_DUAL_STRONGER node=" << node->getId() << " base=" << base
                            << " kind=size: routes have " << got->toString() << ", the chain none\n";
        return;
    }
    if (got && expected->isSubsetOf(*got))
        return;
    SVFUtil::errs() << "AE_DEP_DUAL node=" << node->getId() << " base=" << base << " kind=size: chain "
                    << expected->toString() << ", routes " << (got ? got->toString() : std::string("none"))
                    << " at " << node->toString().substr(0, 160) << '\n';
    std::abort();
}

void AbstractInterpretation::handleCallSite(const ICFGNode* node)
{
    if (const CallICFGNode* callNode = SVFUtil::dyn_cast<CallICFGNode>(node))
    {
        if (isExtCall(callNode))
        {
            handleExtCall(callNode);
        }
        else
        {
            // An extapi.c body without a write model (fgets): apply its
            // writes at the call, then run the body.
            if (ExtAPI::getExtAPI()->externalWriteKind(callNode->getCalledFunction()) ==
                    ExtAPI::ExternalBody)
                utils->applyExternalWrites(callNode);
            // Handle both direct and indirect calls uniformly
            handleFunCall(callNode);
        }
    }
    else
        assert(false && "it is not call node");
}

bool AbstractInterpretation::isExtCall(const CallICFGNode* callNode)
{
    return SVFUtil::isExtCall(callNode->getCalledFunction());
}

void AbstractInterpretation::handleExtCall(const CallICFGNode* callNode)
{
    utils->handleExtAPI(callNode);
    // Keep the external model's result, including an initialized Top. The
    // initialization guard carries that definition without an artificial range.
    for (auto& detector : detectors)
    {
        detector->handleStubFunctions(callNode);
    }
}

/// Get callee function: directly for direct calls, via pointer analysis for
/// indirect calls
const FunObjVar* AbstractInterpretation::getCallee(const CallICFGNode* callNode)
{
    // Direct call: get callee directly from call node
    if (const FunObjVar* callee = callNode->getCalledFunction())
        return callee;

    // Indirect call: resolve callee through pointer analysis
    const auto callsiteMaps = svfir->getIndirectCallsites();
    auto it = callsiteMaps.find(callNode);
    if (it == callsiteMaps.end())
        return nullptr;

    NodeID call_id = it->second;
    if (!hasAbsState(callNode))
        return nullptr;

    const SVF::AddressSet addresses =
        getAddressSet(svfir->getSVFVar(call_id), callNode);
    if (!addresses.isFinite() || addresses.empty())
        return nullptr;

    const ObjVar* object = objectAt(*addresses.begin());
    return object ? SVFUtil::dyn_cast<FunObjVar>(object) : nullptr;
}

/// Handle direct or indirect call: get callee(s), process function body, set return state.
///
/// For direct calls, the callee is known statically.
/// For indirect calls, the previous implementation resolved callees from the abstract
/// state's address domain, which only picked the first address and missed other targets.
/// Since the abstract state's address domain is not an over-approximation for function
/// pointers (it may be uninitialized or incomplete), we now use Andersen's pointer
/// analysis results from the pre-computed call graph, which soundly resolves all
/// possible indirect call targets.
void AbstractInterpretation::handleFunCall(const CallICFGNode *callNode)
{
    if (skipRecursiveCall(callNode))
        return;

    const ICFGNode* retNode = callNode->getRetICFGNode();
    // -ae-context-depth: a call deeper than k runs no callee. Its return site takes the caller's state
    // (cappedReturn in the merges) plus the havoc (capHavoc); its callees run later from a Top entry.
    if (capCall(callNode))
    {
        capRecordTargets(callNode);
        copyAbstractState(callNode, retNode);
        if (ComponentMemoInvalidateReturns())
            componentMemo_.lastContexts.erase(retNode);
        return;
    }
    const auto resumeCall = [&]
    {
        copyAbstractState(callNode, retNode);
        // The caller state replaces the old output of the return component.
        // A memo hit would now leave the copy in place and lose callee flow.
        if (ComponentMemoInvalidateReturns())
            componentMemo_.lastContexts.erase(retNode);
    };

    // Direct call: callee is known
    if (const FunObjVar* callee = callNode->getCalledFunction())
    {
        const ICFGNode* calleeEntry = icfg->getFunEntryICFGNode(callee);
        handleFunction(calleeEntry, callNode);
        resumeCall();
        return;
    }

    // Indirect call: use Andersen's call graph to get all resolved callees.
    if (callGraph->hasIndCSCallees(callNode))
    {
        const auto& calleeSet = callGraph->getIndCSCallees(callNode);
        std::vector<const FunObjVar*> callees(calleeSet.begin(), calleeSet.end());
        if (detSortCallees())
            std::sort(callees.begin(), callees.end(),
                      [](const FunObjVar* a, const FunObjVar* b) { return a->getId() < b->getId(); });
        if (std::FILE* trace = detTrace())
        {
            std::lock_guard<std::mutex> lock(detTraceMutex);
            std::fprintf(trace, "I %u", callNode->getId());
            for (const FunObjVar* callee : callees)
                std::fprintf(trace, " %s", callee->getName().c_str());
            std::fprintf(trace, "\n");
        }
        // AE_PRE_INDIRECT (Boss #7697 item 1): the targets run as sibling tasks of the call's target list. Each task
        // starts from the same call-site state in its own activation (frames are keyed by call and callee); targets
        // whose callee sets conflict keep this order. The exits are joined at the return site, in its in-edge order,
        // as before.
        if (preIndirectOn() && pre::inPhase())
            if (const auto found = preLists_.find(callNode); found != preLists_.end() && found->second.dag.n > 1)
            {
                const PreList& list = found->second;
                const ComponentContext base = callContext();
                const ActTask actTask = actTaskCapture();
                indirectRuns().fetch_add(1, std::memory_order_relaxed);
                pre::run(list.dag, [&](std::uint32_t index)
                {
                    const FunObjVar* callee = list.targets[index];
                    if (isRecursiveFun(callee) && isRecursiveCallSite(callNode, callee))
                        return;
                    ActTaskScope task(actTask);
                    ContextScope scope(base);
                    KeyScope keys(list.keyReads[index], list.keyAdds[index]);
                    const bool access = pre::accessOn && index < list.reads.size();
                    if (access)
                        pre::accessPush(&list.reads[index], &list.writes[index], callNode->getId());
                    pre::KindScope kindScope(1);
                    handleFunction(icfg->getFunEntryICFGNode(callee), callNode);
                    if (access)
                        pre::accessPop();
                });
                resumeCall();
                return;
            }
        // AE_PRE_LOOPSPAN (diagnostic, Boss #7670): an indirect call runs its targets one after another; record
        // each target's span (its body DAG's span plus the time outside it) to bound what running them at once saves.
        const bool targetSpans = pre::loopSpanOn() && pre::inPhase() && callees.size() > 1;
        double sumSpan = 0, maxSpan = 0, sumWall = 0;
        std::string slowest;
        for (const FunObjVar* callee : callees)
        {
            if (callee->isDeclaration() ||
                    (isRecursiveFun(callee) && isRecursiveCallSite(callNode, callee)))
                continue;
            const ICFGNode* calleeEntry = icfg->getFunEntryICFGNode(callee);
            const double start = targetSpans ? pre::spanClock() : 0;
            const std::uint64_t seq = targetSpans ? pre::lastDagSpan().seq : 0;
            handleFunction(calleeEntry, callNode);
            if (targetSpans)
            {
                const double wall = pre::spanClock() - start;
                const pre::DagSpan& body = pre::lastDagSpan();
                const double span = body.seq != seq ? body.span + std::max(0.0, wall - body.wall) : wall;
                sumWall += wall;
                sumSpan += span;
                if (span > maxSpan)
                {
                    maxSpan = span;
                    slowest = callee->getName();
                }
            }
        }
        if (targetSpans)
            loopspan::indirectSpanAdd(callNode, callees.size(), sumWall, sumSpan, maxSpan, slowest);
    }
    // Resume return node from caller's state (context-insensitive)
    resumeCall();
}

bool AbstractInterpretation::mergeStatesFromPredecessors(
    const ICFGNode* node)
{
    OvlAt ovlAt(node);
    readcheck::MergeScope merging(node);
    State merged = bottomState();
    bool hasFeasiblePredecessor = false;
    NodeBS defined;

    for (const ICFGEdge* edge : node->getInEdges())
    {
        const ICFGNode* predecessor = edge->getSrcNode();
        // C: other call sites are not read at all (overlays keep them elsewhere).
        if (SVFUtil::isa<CallCFGEdge>(edge) && !entryJoins(node, predecessor))
            continue;
        if (abstractTrace_.count(predecessor) == 0)
            continue;

        bool shouldMerge = false;
        const IntraCFGEdge* conditional = SVFUtil::dyn_cast<IntraCFGEdge>(edge);
        if (conditional)
            shouldMerge = true;
        else if (SVFUtil::isa<CallCFGEdge>(edge))
        {
            shouldMerge = entryJoins(node, predecessor);
        }
        else if (SVFUtil::isa<RetCFGEdge>(edge))
        {
            const auto* returnSite = SVFUtil::dyn_cast<RetICFGNode>(node);
            // A shared callee exit can be reachable through another caller.
            // Preserve call/return matching even when recursive calls use a
            // TOP summary; the summary resumes through copyAbstractState().
            shouldMerge =
                returnSite && (Options::HandleRecur() == TOP ||
                               abstractTrace_.count(returnSite->getCallICFGNode()) != 0);
        }
        if (!shouldMerge)
            continue;

        State source = state(predecessor);
        if (conditional && conditional->getCondition())
        {
            assumeBranch(conditional, source);
            collectBranchRefinement(conditional, source);
        }
        if (source.isBottom())
            continue;

        merged.joinWith(source);
        if (const auto d = std::as_const(definedValues_).find(predecessor); d != definedValues_.end())
            defined |= d->second;
        hasFeasiblePredecessor = true;
    }

    if (!hasFeasiblePredecessor)
        return false;
    abstractTrace_.insert_or_assign(node, std::move(merged));
    definedValues_.insert_or_assign(node, std::move(defined));
    return true;
}

// Loop / recursion handling (handleLoopOrRecursion + cycle helpers +
// recursion utilities) lives in AELoopRecursion.cpp.

bool AbstractInterpretation::isSyntheticByteTransferStore(const SVFStmt* statement)
{
    const auto* store = SVFUtil::dyn_cast<StoreStmt>(statement);
    if (!store || store->getByteAlignment())
        return false;
    const auto* call = SVFUtil::dyn_cast<CallICFGNode>(store->getICFGNode());
    return call && AbsExtAPI::classifyMemoryTransfer(call->getCalledFunction()) != AbsExtAPI::UNCLASSIFIED;
}

void AbstractInterpretation::handleSVFStatement(const SVFStmt* stmt)
{
    // The PAG's byte-library stores support points-to and sparse routing.
    // Applying them again by field index would overwrite the byte summary.
    if (isSyntheticByteTransferStore(stmt))
        return;
    if (const AddrStmt* addr = SVFUtil::dyn_cast<AddrStmt>(stmt))
    {
        updateStateOnAddr(addr);
    }
    else if (const BinaryOPStmt* binary = SVFUtil::dyn_cast<BinaryOPStmt>(stmt))
    {
        updateStateOnBinary(binary);
    }
    else if (const CmpStmt* cmp = SVFUtil::dyn_cast<CmpStmt>(stmt))
    {
        updateStateOnCmp(cmp);
    }
    else if (SVFUtil::isa<UnaryOPStmt>(stmt))
    {
    }
    else if (SVFUtil::isa<BranchStmt>(stmt))
    {
        // branch stmt is handled in hasBranchES
    }
    else if (const LoadStmt* load = SVFUtil::dyn_cast<LoadStmt>(stmt))
    {
        updateStateOnLoad(load);
    }
    else if (const StoreStmt* store = SVFUtil::dyn_cast<StoreStmt>(stmt))
    {
        updateStateOnStore(store);
    }
    else if (const CopyStmt* copy = SVFUtil::dyn_cast<CopyStmt>(stmt))
    {
        updateStateOnCopy(copy);
    }
    else if (const GepStmt* gep = SVFUtil::dyn_cast<GepStmt>(stmt))
    {
        updateStateOnGep(gep);
    }
    else if (const SelectStmt* select = SVFUtil::dyn_cast<SelectStmt>(stmt))
    {
        updateStateOnSelect(select);
    }
    else if (const PhiStmt* phi = SVFUtil::dyn_cast<PhiStmt>(stmt))
    {
        updateStateOnPhi(phi);
    }
    else if (const CallPE* callPE = SVFUtil::dyn_cast<CallPE>(stmt))
    {
        // To handle Call Edge
        updateStateOnCall(callPE);
    }
    else if (const RetPE* retPE = SVFUtil::dyn_cast<RetPE>(stmt))
    {
        updateStateOnRet(retPE);
    }
    else
        assert(false && "implement this part");
    // NullPtr should not be changed by any statement. If the entry is missing
    // (not yet auto-inserted) we treat that as "unchanged" — only check the
    // entry if it actually exists.
}

namespace
{
/// A finite bound as an int64 offset; infinite or out-of-range bounds take the given infinity.
std::int64_t offsetBound(const SVF::Bound& bound, std::int64_t infinity)
{
    std::int64_t value = 0;
    if (!bound.isFinite() || !bound.value().tryToInt64(value))
        return infinity;
    return value;
}
} // namespace

void AbstractInterpretation::updateStateOnGep(const GepStmt* gep)
{
    const ICFGNode* node = gep->getICFGNode();
    const SVF::Interval offset = getGepElementIndex(gep);
    const auto* base = SVFUtil::cast<ValVar>(gep->getRHSVar());
    const auto bases = getAddressSet(base, node);
    auto addresses = getGepObjAddrs(base, offset, node);
    // I-011: a base that may be inv (but not any) keeps its valid targets plus inv (getGepObjAddrs).
    const bool invBase = i011::on() && bases.mayContainRawAddress() && !bases.hasUnknownObject();
    // I-011 E4: the black hole stands for an unmodelled external's pointer, `any`. Stepping `any` gives `any`; only
    // an inv base gives inv, and null is handled below.
    const bool anyBase = i011::on() && (bases.hasUnknownObject() ||
                                        (bases.isFinite() && std::any_of(bases.begin(), bases.end(), [&](Location l)
    {
        const ObjVar* object = objectAt(l);
        return object && svfir->getBaseObject(object->getId())->isBlackHoleObj();
    })));
    if (!i011::on())
    {
        if (addresses.isBottom() || !bases.isFinite())
            addresses = AddressSet::top();
        else if (bases.hasIntersection(AddressSet::singleton(Location::null())))
        {
            if (offset.isZero())
                addresses.insert(Location::null());
            else
                addresses.joinWith(AddressSet::top());
        }
    }
    else
    {
        if (anyBase)
            addresses.joinWith(AddressSet::objectTop());
        if (bases.mayContainRawAddress())
            addresses.joinWith(AddressSet::rawTop());
        // I-011 E12 (proposed): null plus an offset is still null-derived; dereferencing it is the null-dereference
        // error that check reports, not an unknown target. The offset facet keeps the offset.
        if (bases.contains(Location::null()))
            addresses.insert(Location::null());
    }
    // I-011 E8 (C4): the result points base offset + GEP bytes into the same object. At -field-limit=0 every GEP
    // result is its base object, so the whole byte offset goes into the facet; above it the field object holds it.
    if (AddressSet::offsetsOn() && !addresses.isTop())
    {
        addresses.setOffsetFrom(bases);
        if (Options::MaxFieldLimit() == 0)
        {
            // A GEP that SVF adds for an external model (e.g. memset's destination) has no source element type, so
            // its byte offset is unknown.
            const Interval bytes = gep->getAccessPath().gepSrcPointeeType() ? getGepByteOffset(gep, true)
                                   : Interval::bottom();
            if (bytes.isBottom())
                addresses.addOffset(AddressSet::OffsetMinusInf, AddressSet::OffsetPlusInf);
            else
                addresses.addOffset(offsetBound(bytes.lower(), AddressSet::OffsetMinusInf),
                                    offsetBound(bytes.upper(), AddressSet::OffsetPlusInf));
        }
    }
    updateAddressSet(gep->getLHSVar(), addresses, node);
}

void AbstractInterpretation::updateStateOnSelect(const SelectStmt* select)
{
    const ICFGNode* node = select->getICFGNode();
    const SVF::Interval condition = getInterval(select->getCondition(), node);
    SVF::Interval interval;
    SVF::AddressSet addresses;
    if (condition.isSingleton())
    {
        const SVFVar* selected = condition.isZero() ? select->getFalseValue()
                                 : select->getTrueValue();
        interval = getInterval(selected, node);
        addresses = getAddressSet(selected, node);
    }
    else
    {
        interval = getInterval(select->getTrueValue(), node);
        interval.joinWith(getInterval(select->getFalseValue(), node));
        addresses = getAddressSet(select->getTrueValue(), node);
        addresses.joinWith(getAddressSet(select->getFalseValue(), node));
    }
    updateValue(select->getRes(), interval, addresses, node);

    return;
}

void AbstractInterpretation::updateStateOnPhi(const PhiStmt* phi)
{
    const ICFGNode* icfgNode = phi->getICFGNode();
    SVF::Interval interval = SVF::Interval::bottom();
    SVF::AddressSet addresses = SVF::AddressSet::bottom();
    for (u32_t i = 0; i < phi->getOpVarNum(); i++)
    {
        const ICFGNode* opICFGNode = phi->getOpICFGNode(i);
        if (hasAbsState(opICFGNode))
        {
            bool feasible = true;
            const ICFGEdge* edge =
                icfg->getICFGEdge(opICFGNode, icfgNode, ICFGEdge::IntraCF);
            if (edge)
            {
                const IntraCFGEdge* intraEdge =
                    SVFUtil::cast<IntraCFGEdge>(edge);
                if (intraEdge->getCondition())
                {
                    feasible = isBranchEdgeFeasibleAt(intraEdge, opICFGNode);
                }
            }
            if (feasible)
            {
                const SVF::Interval operandInterval =
                    getInterval(phi->getOpVar(i), opICFGNode);
                interval.joinWith(operandInterval);

                addresses.joinWith(getAddressSet(phi->getOpVar(i),
                                                 opICFGNode));

            }
        }
    }

    updateValue(phi->getRes(), interval, addresses, icfgNode);

}

/// Handle CallPE: phi-like merging of actual parameters from all call sites
/// into the formal parameter at FunEntryICFGNode (e.g., formal =
/// join(actual1@cs1, actual2@cs2, ...))
void AbstractInterpretation::updateStateOnCall(const CallPE* callPE)
{
    const ICFGNode* node = callPE->getICFGNode();
    // -ae-context-depth: a post-pass root's formals are already Top (capInstallTopEntry); it has no call site.
    if (capOn() && capTopEntry(node))
        return;
    const SVFVar* res = callPE->getRes();
    SVF::Interval interval = SVF::Interval::bottom();
    SVF::AddressSet addresses = SVF::AddressSet::bottom();
    // AE_WATCH_CALLPE=<formal id> (diagnostic, one thread): each transfer of
    // that formal, with every joined site and whether it contributed.
    static const long watchFormal = []
    {
        const char* text = std::getenv("AE_WATCH_CALLPE");
        return text ? std::strtol(text, nullptr, 10) : -1L;
    }();
    const bool watch = watchFormal >= 0 && res->getId() == static_cast<NodeID>(watchFormal);
    std::string sites;
    for (u32_t i = 0; i < callPE->getOpVarNum(); i++)
    {
        const ICFGNode* opICFGNode = callPE->getOpCallICFGNode(i);
        const bool joins = entryJoins(node, opICFGNode);
        if (watch && joins)
        {
            const auto* actual = SVFUtil::dyn_cast<ValVar>(callPE->getOpVar(i));
            sites += " site=" + std::to_string(opICFGNode->getId()) + " has_state=" +
                     std::to_string(hasAbsState(opICFGNode)) + " actual=" +
                     std::to_string(callPE->getOpVar(i)->getId());
            if (actual && hasAbsState(opICFGNode))
                sites += " has_value=" + std::to_string(hasAbsValue(actual, opICFGNode));
        }
        if (joins && hasAbsState(opICFGNode))
        {
            CensusVia via(opICFGNode);
            interval.joinWith(getInterval(callPE->getOpVar(i), opICFGNode));
            addresses.joinWith(getAddressSet(callPE->getOpVar(i),
                                             opICFGNode));
        }
    }
    if (watch)
    {
        std::string context;
        for (const CallICFGNode* call : callContext())
            context += " " + std::to_string(call ? call->getId() : 0);
        SVFUtil::errs() << "AE_WATCH_CALLPE formal=" << res->getId() << " ctx" << context << sites
                        << " interval=" << interval.toString() << " addresses=" << addresses.toString() << '\n';
    }
    updateValue(res, interval, addresses, node);

}

// AE_RET_JOIN_OFF=1 (experiment): the old per-RetPE overwrite.
static bool AE_RET_JOIN_OFF()
{
    static const bool off = std::getenv("AE_RET_JOIN_OFF") != nullptr;
    return off;
}

void AbstractInterpretation::updateStateOnRet(const RetPE* retPE)
{
    const ICFGNode* node = retPE->getICFGNode();
    // -ae-context-depth: the result of a call deeper than k is unknown (Top; the black hole for a pointer).
    if (capAny() && cappedReturn(node))
    {
        const bool pointer = retPE->getLHSVar()->isPointer();
        updateValue(retPE->getLHSVar(), pointer ? SVF::Interval::bottom() : SVF::Interval::top(),
                    pointer ? blackHoleAddressSet() : AddressSet::bottom(), node);
        return;
    }
    const auto valueOf = [&](const RetPE* pe, SVF::Interval& interval, AddressSet& addresses)
    {
        AddressSet values = getAddressSet(pe->getRHSVar(), node);
        const FunObjVar* callee = pe->getFunExitICFGNode()->getFun();
        if (pe->getLHSVar()->isPointer() &&
                ExtAPI::getExtAPI()->hasExtFuncAnnotation(callee, "OVERWRITE_EXTAPI_BODY"))
            utils->refinePointerReturn(callee, values);
        interval.joinWith(getInterval(pe->getRHSVar(), node));
        addresses.joinWith(values);
    };
    SVF::Interval interval = SVF::Interval::bottom();
    AddressSet addresses = AddressSet::bottom();
    valueOf(retPE, interval, addresses);
    // An indirect call with several targets has one RetPE per callee at the
    // return site, all assigning the same actual return; assigning each in
    // turn kept only the last. Join every other callee whose exit reached the
    // site (an unreached one has no formal return to read).
    if (!AE_RET_JOIN_OFF())
        for (const SVFStmt* stmt : node->getSVFStmts())
        {
            const auto* other = SVFUtil::dyn_cast<RetPE>(stmt);
            if (!other || other == retPE || other->getLHSVar() != retPE->getLHSVar())
                continue;
            const ICFGNode* exit = other->getFunExitICFGNode();
            if (!hasAbsState(exit) || getAbstractState(exit).isBottom())
                continue;
            valueOf(other, interval, addresses);
        }
    // An external target of an indirect call runs no model (handleFunCall
    // skips declarations) and has no RetPE, so its result is unknown: join
    // the default an undefined result gets (Top, or the black hole for a
    // pointer). Without it a mixed target set returned the internal join only.
    if (!AE_RET_JOIN_OFF())
        if (const auto* retNode = SVFUtil::dyn_cast<RetICFGNode>(node))
        {
            const CallICFGNode* call = retNode->getCallICFGNode();
            bool external = false;
            if (!call->getCalledFunction() && callGraph->hasIndCSCallees(call))
                for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
                    external |= callee->isDeclaration();
            if (external)
            {
                const bool pointer = retPE->getLHSVar()->isPointer();
                interval.joinWith(pointer ? SVF::Interval::bottom() : SVF::Interval::top());
                addresses.joinWith(pointer ? blackHoleAddressSet() : AddressSet::bottom());
            }
        }
    updateValue(retPE->getLHSVar(), interval, addresses, node);
}

void AbstractInterpretation::updateStateOnAddr(const AddrStmt* addr)
{
    const ICFGNode* node = addr->getICFGNode();
    const auto* object = SVFUtil::cast<ObjVar>(addr->getRHSVar());
    SVF::Interval interval = SVF::Interval::bottom();
    SVF::AddressSet addresses = SVF::AddressSet::bottom();
    initializeObjectValue(object, interval, addresses, node);
    if (object->getType()->getKind() == SVFType::SVFIntegerTy &&
            (!SVFUtil::isa<ConstIntObjVar>(object) || !usesWideInteger(*object)))
        interval.meetWith(
            utils->getRangeLimitFromType(addr->getRHSVar()->getType()));
    updateValue(addr->getLHSVar(), interval, addresses, node);
    recordAllocationSize(addr);
    if (addr->isHostedArgv())
        updateMemoryValue(locationOf(object), Interval::bottom(), hostedArgvStartupContents(), node);
    if (addr->isZeroInitialized())
        if (const auto* base = SVFUtil::dyn_cast<BaseObjVar>(object))
            zeroMemoryObject(*base, node);
}

static Interval unsignedWrappingOperation(const BinaryOPStmt& binary, const Interval& lhs,
        const Interval& rhs, unsigned width)
{
    const auto left = SVF::wrapIntegerInterval(lhs, width, false);
    const auto right = SVF::wrapIntegerInterval(rhs, width, false);
    Interval result;
    switch (binary.getOpcode())
    {
    case BinaryOPStmt::Add:
        result = SVF::add(left, right);
        break;
    case BinaryOPStmt::Sub:
        result = SVF::subtract(left, right);
        break;
    case BinaryOPStmt::Mul:
        result = SVF::multiply(left, right);
        break;
    case BinaryOPStmt::Shl:
        result = SVF::shiftLeft(left, rhs);
        break;
    default:
        return Interval::top();
    }
    result.meetWith(SVF::integerRange(width, false));
    return result;
}

void AbstractInterpretation::updateStateOnBinary(const BinaryOPStmt* binary)
{
    const ICFGNode* node = binary->getICFGNode();
    // Treat any unexpected bottom operand as unconstrained for soundness.
    SVF::Interval lhs = getInterval(binary->getOpVar(0), node);
    SVF::Interval rhs = getInterval(binary->getOpVar(1), node);
    if (lhs.isBottom())
        lhs = SVF::Interval::top();
    if (rhs.isBottom())
        rhs = SVF::Interval::top();
    const auto opcode = binary->getOpcode();
    const auto width = integerWidth(*binary->getRes());
    // Preserve the established interval transfer for ordinary integers.
    // Wide LLVM values newly supported by the frontend need bit-level casts.
    const bool wide = width > 64;
    const bool shift = opcode == BinaryOPStmt::Shl || opcode == BinaryOPStmt::LShr ||
                       opcode == BinaryOPStmt::AShr;
    if (wide && shift &&
            !rhs.isSubsetOf(Interval::closed(Rational(0), Rational(width - 1))))
    {
        updateInterval(binary->getRes(), Interval::top(), node);
        return;
    }

    if (wide && (opcode == BinaryOPStmt::UDiv || opcode == BinaryOPStmt::URem ||
                 opcode == BinaryOPStmt::LShr))
    {
        lhs = SVF::wrapIntegerInterval(lhs, width, false);
        if (!shift)
            rhs = SVF::wrapIntegerInterval(rhs, width, false);
    }

    SVF::Interval result;
    switch (opcode)
    {
    case BinaryOPStmt::Add:
    case BinaryOPStmt::FAdd:
        result = SVF::add(lhs, rhs);
        break;
    case BinaryOPStmt::Sub:
    case BinaryOPStmt::FSub:
        result = SVF::subtract(lhs, rhs);
        break;
    case BinaryOPStmt::Mul:
    case BinaryOPStmt::FMul:
        result = SVF::multiply(lhs, rhs);
        break;
    case BinaryOPStmt::SDiv:
    case BinaryOPStmt::FDiv:
    case BinaryOPStmt::UDiv:
        result = SVF::divide(lhs, rhs);
        break;
    case BinaryOPStmt::SRem:
    case BinaryOPStmt::FRem:
    case BinaryOPStmt::URem:
        result = SVF::remainder(lhs, rhs);
        break;
    case BinaryOPStmt::Xor:
        result = SVF::bitwiseXor(lhs, rhs);
        break;
    case BinaryOPStmt::And:
        result = SVF::bitwiseAnd(lhs, rhs);
        break;
    case BinaryOPStmt::Or:
        result = SVF::bitwiseOr(lhs, rhs);
        break;
    case BinaryOPStmt::AShr:
        result = SVF::shiftRight(lhs, rhs);
        break;
    case BinaryOPStmt::Shl:
        result = SVF::shiftLeft(lhs, rhs);
        break;
    case BinaryOPStmt::LShr:
        result = SVF::shiftRight(lhs, rhs);
        break;
    default:
        assert(false && "undefined binary: ");
    }
    if (wide && !result.isTop())
    {
        // No-wrap flags constrain the result on defined executions. Retain
        // the defined portion of an interval that also contains overflow.
        if (binary->hasNoUnsignedWrap())
        {
            auto defined = unsignedWrappingOperation(*binary, lhs, rhs, width);
            if (!binary->hasNoSignedWrap() || defined.isBottom())
                result = std::move(defined);
        }
        if (binary->hasNoSignedWrap())
            result.meetWith(SVF::integerRange(width, true));

        result = result.isBottom() ? Interval::top()
                 : SVF::wrapIntegerInterval(result, width, true);
    }
    updateInterval(binary->getRes(), result, node);
}

void AbstractInterpretation::updateStateOnCmp(const CmpStmt* cmp)
{
    const ICFGNode* node = cmp->getICFGNode();
    SVF::Interval lhsInterval = getInterval(cmp->getOpVar(0), node);
    SVF::Interval rhsInterval = getInterval(cmp->getOpVar(1), node);
    const SVF::AddressSet lhsAddresses = getAddressSet(cmp->getOpVar(0), node);
    const SVF::AddressSet rhsAddresses = getAddressSet(cmp->getOpVar(1), node);
    // Undef and poison use the pointer-typed BlkPtr regardless of operand type.
    const unsigned typedOperand = cmp->getOpVar(0)->getId() == svfir->getBlkPtr() ? 1 : 0;
    const bool addressComparison = cmp->getOpVar(typedOperand)->isPointer();
    SVF::Interval result =
        SVF::Interval::closed(SVF::Rational(0), SVF::Rational(1));
    const auto boolean = [](bool value)
    {
        return SVF::Interval::singleton(SVF::Rational(value ? 1 : 0));
    };

    if (!addressComparison)
    {
        if (lhsInterval.isBottom()) lhsInterval = SVF::Interval::top();
        if (rhsInterval.isBottom()) rhsInterval = SVF::Interval::top();
    }
    const auto predicate = cmp->getPredicate();
    if (predicate == CmpStmt::FCMP_FALSE)
        result = boolean(false);
    else if (predicate == CmpStmt::FCMP_TRUE)
        result = boolean(true);
    else if (predicate == CmpStmt::FCMP_ORD || predicate == CmpStmt::FCMP_UNO)
    {
        // NaN is not tracked, so either outcome is possible.
    }
    else if (addressComparison)
    {
        const bool unknownAddress = hasUnknownPointerAddress(lhsAddresses) ||
                                    hasUnknownPointerAddress(rhsAddresses);
        const bool exact = lhsAddresses.isSingleton() &&
                           rhsAddresses.isSingleton() && !unknownAddress;
        const bool disjoint = lhsAddresses.isFinite() &&
                              rhsAddresses.isFinite() &&
                              !lhsAddresses.isBottom() &&
                              !rhsAddresses.isBottom() &&
                              !unknownAddress &&
                              !lhsAddresses.hasIntersection(rhsAddresses);
        switch (predicate)
        {
        case CmpStmt::ICMP_EQ:
        case CmpStmt::FCMP_OEQ:
        case CmpStmt::FCMP_UEQ:
            if (exact)
                result =
                    boolean(*lhsAddresses.begin() == *rhsAddresses.begin());
            else if (disjoint)
                result = boolean(false);
            break;
        case CmpStmt::ICMP_NE:
        case CmpStmt::FCMP_ONE:
        case CmpStmt::FCMP_UNE:
            if (exact)
                result =
                    boolean(*lhsAddresses.begin() != *rhsAddresses.begin());
            else if (disjoint)
                result = boolean(true);
            break;
        case CmpStmt::ICMP_UGT:
        case CmpStmt::ICMP_SGT:
        case CmpStmt::FCMP_OGT:
        case CmpStmt::FCMP_UGT:
        case CmpStmt::ICMP_UGE:
        case CmpStmt::ICMP_SGE:
        case CmpStmt::FCMP_OGE:
        case CmpStmt::FCMP_UGE:
        case CmpStmt::ICMP_ULT:
        case CmpStmt::ICMP_SLT:
        case CmpStmt::FCMP_OLT:
        case CmpStmt::FCMP_ULT:
        case CmpStmt::ICMP_ULE:
        case CmpStmt::ICMP_SLE:
        case CmpStmt::FCMP_OLE:
        case CmpStmt::FCMP_ULE:
            // Object identifiers do not encode pointer order.
            break;
        default:
            assert(false && "undefined pointer compare");
        }
    }
    else
    {
        const auto width = integerWidth(*cmp->getOpVar(typedOperand));
        const bool unsignedOrder = predicate >= CmpStmt::ICMP_UGT &&
                                   predicate <= CmpStmt::ICMP_ULE;
        if (width > 64 && unsignedOrder)
        {
            lhsInterval = SVF::wrapIntegerInterval(lhsInterval, width, false);
            rhsInterval = SVF::wrapIntegerInterval(rhsInterval, width, false);
        }
        // An LLVM comparison remains Boolean even if a sparse operand
        // summary is unavailable.
        switch (predicate)
        {
        case CmpStmt::ICMP_EQ:
        case CmpStmt::FCMP_OEQ:
        case CmpStmt::FCMP_UEQ:
            result = SVF::equalTo(lhsInterval, rhsInterval);
            break;
        case CmpStmt::ICMP_NE:
        case CmpStmt::FCMP_ONE:
        case CmpStmt::FCMP_UNE:
            result = SVF::notEqualTo(lhsInterval, rhsInterval);
            break;
        case CmpStmt::ICMP_UGT:
        case CmpStmt::ICMP_SGT:
        case CmpStmt::FCMP_OGT:
        case CmpStmt::FCMP_UGT:
            result = SVF::greaterThan(lhsInterval, rhsInterval);
            break;
        case CmpStmt::ICMP_UGE:
        case CmpStmt::ICMP_SGE:
        case CmpStmt::FCMP_OGE:
        case CmpStmt::FCMP_UGE:
            result = SVF::greaterEqual(lhsInterval, rhsInterval);
            break;
        case CmpStmt::ICMP_ULT:
        case CmpStmt::ICMP_SLT:
        case CmpStmt::FCMP_OLT:
        case CmpStmt::FCMP_ULT:
            result = SVF::lessThan(lhsInterval, rhsInterval);
            break;
        case CmpStmt::ICMP_ULE:
        case CmpStmt::ICMP_SLE:
        case CmpStmt::FCMP_OLE:
        case CmpStmt::FCMP_ULE:
            result = SVF::lessEqual(lhsInterval, rhsInterval);
            break;
        default:
            assert(false && "undefined numerical compare");
        }

    }

    if (!addressComparison && predicate != CmpStmt::FCMP_FALSE &&
            predicate != CmpStmt::FCMP_TRUE && predicate != CmpStmt::FCMP_ORD &&
            predicate != CmpStmt::FCMP_UNO)
    {
        if (lhsInterval.isBottom() || rhsInterval.isBottom())
            result = SVF::Interval::bottom();
        else if (lhsInterval.isTop() || rhsInterval.isTop())
            result = SVF::Interval::top();
    }
    updateInterval(cmp->getRes(), result, node);
}

void AbstractInterpretation::updateStateOnLoad(const LoadStmt* load)
{
    const ICFGNode* node = load->getICFGNode();
    if (const auto modeled = utils->hostedArgvContents(load))
    {
        updateAddressSet(load->getLHSVar(), *modeled, node);
        return;
    }
    SVF::Interval interval;
    SVF::AddressSet addresses;
    bool numericalMayBeUninitialized = false;
    loadValue(SVFUtil::cast<ValVar>(load->getRHSVar()), load->getLHSVar()->getType(),
              interval, addresses, numericalMayBeUninitialized, node, load->getByteAlignment());

    updateValue(load->getLHSVar(), interval, addresses, node);
    if (numericalMayBeUninitialized)
        addUninitializedNumericalAlternative(load->getLHSVar(), node);

}

void AbstractInterpretation::updateStateOnStore(const StoreStmt* store)
{
    const ICFGNode* node = store->getICFGNode();

    // D-079: only a program store may take the whole-scalar strong write (S5: external models stay weak).
    struct ProgramStore
    {
        explicit ProgramStore(const SVFType* type)
        {
            programStoreType_ = type;
            programStoreStrong_ = false;
        }
        ~ProgramStore()
        {
            programStoreType_ = nullptr;
        }
    } scope(store->getRHSVar()->getType());
    storeValue(SVFUtil::cast<ValVar>(store->getLHSVar()),
               getInterval(store->getRHSVar(), node),
               getAddressSet(store->getRHSVar(), node), node, store->getRHSVar()->getType(),
               store->getByteAlignment());
    // D-079 S3 (strict): a store the static must-write rule counts as a kill must be strong at run time whenever it
    // writes at all (its pointer has addresses).
    static const bool strict = std::getenv("AE_DEP_STRICT") && std::string(std::getenv("AE_DEP_STRICT")) == "1";
    if (strict && i011::d079() && !programStoreStrong_)
        if (const BaseObjVar* base = staticScalarKill(store))
        {
            const AddressSet pointees = getAddressSet(SVFUtil::cast<ValVar>(store->getLHSVar()), node);
            if (!pointees.isBottom())
            {
                SVFUtil::errs() << "AE_D079_WEAK_KILL node=" << node->getId() << " base=" << base->getName() << " "
                                << node->getSourceLoc() << '\n';
                std::abort();
            }
        }
}

void AbstractInterpretation::updateStateOnCopy(const CopyStmt* copy)
{
    const ICFGNode* node = copy->getICFGNode();
    const SVFVar* lhsVar = copy->getLHSVar();
    const SVFVar* rhsVar = copy->getRHSVar();

    const SVF::Interval rhsInterval = getInterval(rhsVar, node);
    const SVF::AddressSet rhsAddresses = getAddressSet(rhsVar, node);

    if (copy->getCopyKind() == CopyStmt::COPYVAL)
    {
        updateValue(lhsVar, rhsInterval, rhsAddresses, node);
    }
    else if (copy->getCopyKind() == CopyStmt::ZEXT)
    {
        const auto bits = integerWidth(*rhsVar);
        if (bits && (bits > 64 || usesWideInteger(*lhsVar)))
            updateInterval(lhsVar, SVF::wrapIntegerInterval(rhsInterval, bits, false), node);
        else
        {
            const auto storageBits = rhsVar->getType()->getByteSize() * 8;
            updateInterval(lhsVar, bits && rhsInterval.isSingleton()
                           ? (storageBits == 64 ? rhsInterval
                              : SVF::zeroExtendIntegerInterval(rhsInterval, storageBits, true))
                           : SVF::Interval::top(), node);
        }
    }
    else if (copy->getCopyKind() == CopyStmt::SEXT)
    {
        const auto bits = integerWidth(*rhsVar);
        const auto interval = bits == 1 && usesWideInteger(*lhsVar)
                              ? SVF::wrapIntegerInterval(rhsInterval, bits, true)
                              : rhsInterval;
        updateInterval(lhsVar, interval, node);
    }
    else if (copy->getCopyKind() == CopyStmt::FPTOSI)
    {
        updateInterval(lhsVar, rhsInterval, node);
    }
    else if (copy->getCopyKind() == CopyStmt::FPTOUI)
    {
        updateInterval(lhsVar, rhsInterval, node);
    }
    else if (copy->getCopyKind() == CopyStmt::SITOFP)
    {
        updateInterval(lhsVar, rhsInterval, node);
    }
    else if (copy->getCopyKind() == CopyStmt::UITOFP)
    {
        updateInterval(lhsVar, rhsInterval, node);
    }
    else if (copy->getCopyKind() == CopyStmt::TRUNC)
    {
        const auto* type = SVFUtil::dyn_cast<SVFIntegerType>(lhsVar->getType());
        if (!type)
            updateInterval(lhsVar, SVF::Interval::top(), node);
        else if (usesWideInteger(*rhsVar) || usesWideInteger(*lhsVar))
        {
            const auto bits = integerWidth(*lhsVar);
            updateInterval(lhsVar, SVF::wrapIntegerInterval(rhsInterval, bits, bits != 1), node);
        }
        else
            updateInterval(lhsVar, SVF::wrapIntegerInterval(rhsInterval,
                    type->getByteSize() * 8, type->isSigned()), node);
    }
    else if (copy->getCopyKind() == CopyStmt::FPTRUNC)
    {
        updateInterval(lhsVar, rhsInterval, node);
    }
    else if (copy->getCopyKind() == CopyStmt::INTTOPTR)
    {
        // Preserve the existing policy: no value is assigned by this cast. I-011 (claim boundary): an int->ptr value is
        // any valid exposed pointer or null; left unassigned it read as bottom, so a store through it wrote nothing.
        if (i011::on())
        {
            AddressSet any = AddressSet::objectTop();
            any.insert(Location::null());
            updateAddressSet(lhsVar, any, node);
        }
    }
    else if (copy->isPtr2Int())
    {
        updateInterval(lhsVar, SVF::Interval::top(), node);
    }
    else if (copy->getCopyKind() == CopyStmt::BITCAST)
    {
        if (!rhsAddresses.isBottom())
            updateValue(lhsVar, rhsInterval, rhsAddresses, node);
    }
    else
        assert(false && "undefined copy kind");
}
