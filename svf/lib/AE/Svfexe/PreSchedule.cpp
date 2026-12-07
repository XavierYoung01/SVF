//===- PreSchedule.cpp -- Task DAGs of the pre-scheduled AE runtime -------===//
//
// Before the fixpoint, every WTO component list (a function's top level and
// each loop body) gets a DAG over its components: component j follows an
// earlier component i whenever i's write set meets j's read or write set, or
// i's read set meets j's write set. The sets name ICFG nodes whose engine
// tables (states, defined values, memory supports, memo inputs) a component's
// handling may touch: its own nodes, their ICFG predecessors, the definition
// nodes of the variables their statements use, the sources of the memory
// routes into them, and, for a call, every node of every function the call
// may activate (transitively), together with those functions' call sites,
// which their entries read.
//
//===----------------------------------------------------------------------===//

#include "AE/Svfexe/AbstractInterpretation.h"
#include "AE/Svfexe/PreRuntime.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/CallGraph.h"
#include "Graphs/ICFG.h"
#include "Util/ExtAPI.h"
#include "Util/SVFUtil.h"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdlib>
#include <cstdio>

using namespace SVF;

namespace
{
thread_local summary::Cache::Context* tlsContext = nullptr;

struct Sets
{
    NodeBS reads;
    NodeBS writes;
    NodeBS adds; // field-set keys a creator adds (E1); adds commute
};

// Field-set keys (E1) sit above every ICFG node id: ALL, ANY, then one per
// base object.
NodeID keyOffset = 0;
inline NodeID keyAll()
{
    return keyOffset;
}
inline NodeID keyAny()
{
    return keyOffset + 1;
}
inline NodeID keyBase(NodeID base)
{
    return keyOffset + 2 + base;
}
thread_local const NodeBS* tlsKeyReads = nullptr;
thread_local const NodeBS* tlsKeyAdds = nullptr;
thread_local const ICFGNode* tlsKeyNode = nullptr;
std::atomic<std::uint64_t> keyChecks{0}, missAdd{0}, missRead{0}, missAll{0};
std::atomic<std::uint64_t> scatterSkipped{0}, scatterOutsideChanges{0};
// AE_PRE_KEYS: order field creations against field-set walks with key edges
// (E1 measurement); off, field-set walks are outside the claim (Room #1717).
bool keyEdges()
{
    static const bool on = std::getenv("AE_PRE_KEYS") != nullptr;
    return on;
}

void reportMiss(const char* kind, NodeID base)
{
    static std::atomic<int> printed{0};
    static const bool verbose = std::getenv("AE_PRE_KEYS_VERBOSE") != nullptr;
    if (verbose && printed.fetch_add(1) < 200)
    {
        const SVFVar* var = base ? PAG::getPAG()->getSVFVar(base) : nullptr;
        std::fprintf(stderr, "AE_PRE_KEYS_MISS %s base=%u %s node=%s\n", kind, base,
                     var ? var->getName().c_str() : "",
                     tlsKeyNode ? tlsKeyNode->toString().substr(0, 160).c_str() : "?");
    }
}

void collectNodes(const ICFGWTOComp* comp, std::vector<const ICFGNode*>& nodes)
{
    if (const auto* singleton = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp))
    {
        nodes.push_back(singleton->getICFGNode());
        return;
    }
    const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(comp);
    nodes.push_back(cycle->head()->getICFGNode());
    for (const ICFGWTOComp* child : cycle->getWTOComponents())
        collectNodes(child, nodes);
}

void collectCycles(const ICFGWTOComp* comp, std::vector<const ICFGCycleWTO*>& cycles)
{
    if (const auto* cycle = SVFUtil::dyn_cast<ICFGCycleWTO>(comp))
    {
        cycles.push_back(cycle);
        for (const ICFGWTOComp* child : cycle->getWTOComponents())
            collectCycles(child, cycles);
    }
}
} // namespace

AbstractInterpretation::ComponentContext& AbstractInterpretation::callContext()
{
    return tlsContext ? *tlsContext : activeCallContext_;
}

AbstractInterpretation::ContextScope::ContextScope(const ComponentContext& base)
    : local(base), saved(tlsContext)
{
    tlsContext = &local;
}

AbstractInterpretation::ContextScope::~ContextScope()
{
    tlsContext = saved;
}

AbstractInterpretation::KeyScope::KeyScope(const NodeBS& reads, const NodeBS& adds)
    : savedReads(tlsKeyReads), savedAdds(tlsKeyAdds)
{
    tlsKeyReads = &reads;
    tlsKeyAdds = &adds;
}

AbstractInterpretation::KeyScope::~KeyScope()
{
    tlsKeyReads = savedReads;
    tlsKeyAdds = savedAdds;
}

void AbstractInterpretation::preNoteNode(const ICFGNode* node)
{
    tlsKeyNode = node;
}

bool AbstractInterpretation::preInCycle(const ICFGNode* head, const ICFGNode* node) const
{
    const auto found = preCycleNodes_.find(head);
    return found != preCycleNodes_.end() && found->second.testShared(node->getId());
}

bool AbstractInterpretation::preValueUnchanged(const ValVar* var, const SVF::Interval& interval,
        const SVF::AddressSet& addresses, const ICFGNode* node) const
{
    const auto defined = std::as_const(definedValues_).find(node);
    if (defined == definedValues_.end() || !defined->second.testShared(var->getId()))
        return false;
    if (!adapter_.contains(*var))
        return true;
    const auto found = std::as_const(abstractTrace_).find(node);
    if (found == abstractTrace_.end())
        return false;
    const State& state = found->second;
    if (state.isBottomDomain())
        return true;
    // assignValue leaves the interval, the address set and, when tracked,
    // both initialisation facets as functions of the written value.
    const SVF::Variable variable = adapter_.variable(*var);
    if (!(state.interval(variable) == interval) || !(state.addressSet(variable) == addresses))
        return false;
    if (!state.tracksInitialization())
        return true;
    const auto facets = state.coordinateInitialization(variable);
    const auto expected = [](bool bottom)
    {
        return bottom ? InitializationState::Uninitialized : InitializationState::Initialized;
    };
    return facets.numeric == expected(interval.isBottom()) &&
           facets.address == expected(addresses.isBottom());
}

bool AbstractInterpretation::preCountScatter()
{
    static const bool on = std::getenv("AE_PRE_SCATTER_COUNT") != nullptr;
    return on;
}

void AbstractInterpretation::preparePreCycles()
{
    for (const auto& [fun, wto] : preAnalysis->getFuncToWTO())
    {
        (void)fun;
        std::vector<const ICFGCycleWTO*> cycles;
        for (const ICFGWTOComp* comp : wto->getWTOComponents())
            collectCycles(comp, cycles);
        for (const ICFGCycleWTO* cycle : cycles)
        {
            std::vector<const ICFGNode*> inside;
            collectNodes(cycle, inside);
            NodeBS& members = preCycleNodes_[cycle->head()->getICFGNode()];
            for (const ICFGNode* member : inside)
                members.set(member->getId());
        }
    }
}

void AbstractInterpretation::preNoteOutsideWrite(bool changed)
{
    (changed ? scatterOutsideChanges : scatterSkipped).fetch_add(1, std::memory_order_relaxed);
}

void AbstractInterpretation::preAddBaseReads(const NodeBS& bases, NodeBS& reads)
{
    if (bases.empty())
        return;
    for (NodeID base : bases)
        reads.set(keyBase(base));
    reads.set(keyAny());
}

void AbstractInterpretation::preCheckAdd(NodeID baseId)
{
    if (!keyEdges() || !tlsKeyAdds || !pre::inPhase())
        return;
    keyChecks.fetch_add(1, std::memory_order_relaxed);
    if (!tlsKeyAdds->testShared(keyBase(baseId)) && !tlsKeyAdds->testShared(keyAny()))
    {
        missAdd.fetch_add(1, std::memory_order_relaxed);
        reportMiss("add", baseId);
    }
}

void AbstractInterpretation::preCheckRead(NodeID baseId)
{
    if (!keyEdges() || !tlsKeyReads || !pre::inPhase())
        return;
    keyChecks.fetch_add(1, std::memory_order_relaxed);
    if (!tlsKeyReads->testShared(keyBase(baseId)) && !tlsKeyReads->testShared(keyAll()))
    {
        missRead.fetch_add(1, std::memory_order_relaxed);
        reportMiss("read", baseId);
    }
}

void AbstractInterpretation::preCheckAll()
{
    if (!keyEdges() || !tlsKeyReads || !pre::inPhase())
        return;
    keyChecks.fetch_add(1, std::memory_order_relaxed);
    if (!tlsKeyReads->testShared(keyAll()))
    {
        missAll.fetch_add(1, std::memory_order_relaxed);
        reportMiss("all", 0);
    }
}

void AbstractInterpretation::preReportKeys()
{
    if (keyEdges())
        std::fprintf(stderr, "AE_PRE_KEYS checks=%llu violations add=%llu read=%llu all=%llu\n",
                     (unsigned long long)keyChecks.load(), (unsigned long long)missAdd.load(),
                     (unsigned long long)missRead.load(), (unsigned long long)missAll.load());
    std::fprintf(stderr, "AE_PRE_SCATTER outside_unchanged=%llu outside_changed=%llu\n",
                 (unsigned long long)scatterSkipped.load(),
                 (unsigned long long)scatterOutsideChanges.load());
}

void AbstractInterpretation::preBaseKeys(const ICFGNode* node, NodeBS& reads, NodeBS& adds)
{
    auto* pta = preAnalysis->getPointerAnalysis();
    const BaseObjVar* blackHole = svfir->getBaseObject(svfir->getBlackHoleNode());
    // Base objects var may point to; false when the points-to set holds the
    // black hole (the engine's address set may then be unknown).
    const auto basesOf = [&](const SVFVar* var, NodeBS& bases)
    {
        const auto& points = pta->getPts(var->getId());
        for (NodeID id : points)
            if (const BaseObjVar* base = svfir->getBaseObject(id))
                bases.set(base->getId());
        return !pta->containBlackHoleNode(points);
    };
    // A creator adds ALL and its bases (ANY when unknown); freed memory is
    // replaced by the black hole object.
    const auto creator = [&](const NodeBS& bases, bool known)
    {
        adds.set(keyAll());
        for (NodeID base : bases)
            adds.set(keyBase(base));
        if (blackHole)
            adds.set(keyBase(blackHole->getId()));
        if (!known)
            adds.set(keyAny());
    };
    // A walker reads its bases (ALL when unknown).
    const auto walker = [&](const NodeBS& bases, bool known)
    {
        preAddBaseReads(bases, reads);
        if (!known)
            reads.set(keyAll());
    };
    for (const SVFStmt* stmt : node->getSVFStmts())
    {
        if (const auto* gep = SVFUtil::dyn_cast<GepStmt>(stmt))
        {
            NodeBS bases;
            const bool known = basesOf(gep->getRHSVar(), bases);
            creator(bases, known);
        }
        else if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(stmt))
        {
            NodeBS bases;
            const bool known = basesOf(store->getLHSVar(), bases);
            walker(bases, known);
        }
        else if (const auto* addr = SVFUtil::dyn_cast<AddrStmt>(stmt))
        {
            // Zero-initialised objects are zeroed field by field.
            const BaseObjVar* base = addr->isZeroInitialized()
                                     ? svfir->getBaseObject(addr->getRHSVarID()) : nullptr;
            if (base)
            {
                NodeBS bases;
                bases.set(base->getId());
                walker(bases, true);
            }
        }
    }
    // External models create string fields and walk byte-copy, zeroing and
    // store destinations through any pointer argument or the returned pointer.
    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
        if (isExtCall(call))
        {
            NodeBS bases;
            bool known = true;
            for (const ValVar* actual : call->getActualParms())
                if (actual->isPointer())
                    known &= basesOf(actual, bases);
            if (const SVFVar* ret = call->getRetICFGNode()->getActualRet())
                if (ret->isPointer())
                    known &= basesOf(ret, bases);
            creator(bases, known);
            walker(bases, known);
        }
}

void AbstractInterpretation::preNodeSets(const ICFGNode* node, NodeBS& reads, NodeBS& writes)
{
    reads.set(node->getId());
    writes.set(node->getId());
    for (const ICFGEdge* edge : node->getInEdges())
        reads.set(edge->getSrcNode()->getId());
    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
    {
        // handleFunCall copies the call's state to its return site.
        const ICFGNode* ret = call->getRetICFGNode();
        reads.set(ret->getId());
        writes.set(ret->getId());
    }
    if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
        reads.set(ret->getCallICFGNode()->getId());
}

const AbstractInterpretation::PreList& AbstractInterpretation::preList(const void* owner) const
{
    const auto found = preLists_.find(owner);
    if (found == preLists_.end())
    {
        SVFUtil::errs() << "AE_PRE_THREADS: no task DAG for a component list\n";
        std::abort();
    }
    return found->second;
}

void AbstractInterpretation::preReserve(std::size_t slots)
{
    abstractTrace_.reserveNodes(slots);
    definedValues_.reserveNodes(slots);
    componentMemo_.lastContexts.reserveNodes(slots);
    allAnalyzedNodes.reserveNodes(slots);
}

void AbstractInterpretation::preparePreSchedule()
{
    const auto start = std::chrono::steady_clock::now();
    std::size_t slots = 0;
    for (const auto& item : *icfg)
        slots = std::max<std::size_t>(slots, item.first + 1);
    preReserve(slots);
    keyOffset = static_cast<NodeID>(slots);
    // Lazily computed engine values are filled before the phase, so tasks only
    // read them: hosted argument strings, the field-set entry of every base
    // object, and ExtAPI's per-function annotations, which getExtFuncAnnotations
    // inserts on first lookup (the race of 91951; P1's fix 4efa9117).
    if (RelationalOptions::HostedArgv())
        (void)hostedArgvStrings();
    // Andersen's getPts inserts an empty set on a miss (MutablePTData), and
    // tasks look up pointers in byte-copy models; fill every pointer's entry.
    auto* pointsTo = preAnalysis->getPointerAnalysis();
    for (const auto& [id, var] : *svfir)
    {
        if (const auto* base = SVFUtil::dyn_cast<BaseObjVar>(var))
            (void)svfir->getAllFieldsObjVars(base);
        if (const auto* fun = SVFUtil::dyn_cast<FunObjVar>(var))
            (void)ExtAPI::getExtAPI()->getExtFuncAnnotations(fun);
        if (SVFUtil::isa<ValVar>(var) && var->isPointer())
            (void)pointsTo->getPts(id);
    }
    const auto& funcToWTO = preAnalysis->getFuncToWTO();
    preparePreCycles();

    // Nodes per function and the local sets of every node.
    Map<const FunObjVar*, std::vector<const ICFGNode*>> funNodes;
    Map<const ICFGNode*, Sets> nodeSets;
    Map<const ICFGNode*, std::vector<const FunObjVar*>> callees;
    for (const auto& [fun, wto] : funcToWTO)
    {
        std::vector<const ICFGNode*>& nodes = funNodes[fun];
        for (const ICFGWTOComp* comp : wto->getWTOComponents())
            collectNodes(comp, nodes);
        for (const ICFGNode* node : nodes)
        {
            Sets& sets = nodeSets[node];
            preNodeSets(node, sets.reads, sets.writes);
            if (keyEdges())
                preBaseKeys(node, sets.reads, sets.adds);
            static const char* keyFun = std::getenv("AE_PRE_KEYFUN");
            if (keyFun && fun->getName() == keyFun)
            {
                std::string line;
                for (NodeID k : sets.reads)
                    if (k >= keyOffset + 2)
                        line += " r:" + svfir->getSVFVar(k - keyOffset - 2)->getName();
                    else if (k >= keyOffset)
                        line += k == keyAll() ? " r:ALL" : " r:ANY";
                for (NodeID k : sets.adds)
                    if (k >= keyOffset + 2)
                        line += " a:" + svfir->getSVFVar(k - keyOffset - 2)->getName();
                    else
                        line += k == keyAll() ? " a:ALL" : " a:ANY";
                if (!line.empty())
                    std::fprintf(stderr, "AE_PRE_KEYNODE %u %s%s\n", node->getId(),
                                 node->toString().substr(0, 60).c_str(), line.c_str());
            }
            const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
            if (!call || isExtCall(call))
                continue;
            std::vector<const FunObjVar*>& targets = callees[node];
            if (const FunObjVar* callee = call->getCalledFunction())
                targets.push_back(callee);
            else if (callGraph->hasIndCSCallees(call))
                for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
                    if (!callee->isDeclaration())
                        targets.push_back(callee);
        }
    }

    // Function closures: a function's nodes' sets and those of every
    // function it may activate.
    Map<const FunObjVar*, Sets> closure;
    for (const auto& [fun, nodes] : funNodes)
    {
        Sets& sets = closure[fun];
        for (const ICFGNode* node : nodes)
        {
            sets.reads |= nodeSets[node].reads;
            sets.writes |= nodeSets[node].writes;
            sets.adds |= nodeSets[node].adds;
        }
    }
    for (bool changed = true; changed;)
    {
        changed = false;
        for (const auto& [fun, nodes] : funNodes)
        {
            Sets& sets = closure[fun];
            for (const ICFGNode* node : nodes)
            {
                const auto targets = callees.find(node);
                if (targets == callees.end())
                    continue;
                for (const FunObjVar* callee : targets->second)
                {
                    const auto other = closure.find(callee);
                    if (other == closure.end() || &other->second == &sets)
                        continue;
                    changed |= (sets.reads |= other->second.reads);
                    changed |= (sets.writes |= other->second.writes);
                    changed |= (sets.adds |= other->second.adds);
                }
            }
        }
    }

    static const bool span = std::getenv("AE_PRE_SPAN") != nullptr;
    // AE_PRE_SPAN: what a callee activation touches outside the functions it
    // may activate (if those had per-activation states): extReads are the
    // other call sites and their actual parameters, which v2.2's entry join
    // reads; extWrites should be empty.
    Map<const FunObjVar*, Sets> external;
    Map<const ICFGNode*, Sets> localSets;
    if (span)
    {
        Map<const FunObjVar*, Set<const FunObjVar*>> reach;
        for (const auto& [fun, nodes] : funNodes)
        {
            Set<const FunObjVar*>& seen = reach[fun];
            std::vector<const FunObjVar*> work{fun};
            seen.insert(fun);
            while (!work.empty())
            {
                const FunObjVar* f = work.back();
                work.pop_back();
                const auto fn = funNodes.find(f);
                if (fn == funNodes.end())
                    continue;
                for (const ICFGNode* node : fn->second)
                    if (const auto t = callees.find(node); t != callees.end())
                        for (const FunObjVar* callee : t->second)
                            if (seen.insert(callee).second)
                                work.push_back(callee);
            }
        }
        for (const auto& [fun, seen] : reach)
        {
            NodeBS inside;
            for (const FunObjVar* f : seen)
                if (const auto fn = funNodes.find(f); fn != funNodes.end())
                    for (const ICFGNode* node : fn->second)
                        inside.set(node->getId());
            // Field-set keys stay with the activation (the PAG is shared).
            for (NodeID key : closure[fun].reads)
                if (key >= keyOffset)
                    inside.set(key);
            Sets& ext = external[fun];
            ext.reads = closure[fun].reads;
            ext.reads.intersectWithComplement(inside);
            ext.writes = closure[fun].writes;
            ext.writes.intersectWithComplement(inside);
        }
        for (const auto& [node, sets] : nodeSets)
        {
            Sets& local = localSets[node];
            local = sets;
            if (SVFUtil::isa<RetICFGNode>(node))
                for (const ICFGEdge* edge : node->getInEdges())
                    if (SVFUtil::isa<RetCFGEdge>(edge))
                        local.reads.reset(edge->getSrcNode()->getId());
        }
    }
    // Local sets of a component (callees private) and its call-site reads.
    const auto altSets = [&](const ICFGWTOComp* comp, Sets& local, NodeBS& sites)
    {
        std::vector<const ICFGNode*> nodes;
        collectNodes(comp, nodes);
        for (const ICFGNode* node : nodes)
        {
            local.reads |= localSets[node].reads;
            local.writes |= localSets[node].writes;
            local.adds |= localSets[node].adds;
            const auto targets = callees.find(node);
            if (targets == callees.end())
                continue;
            for (const FunObjVar* callee : targets->second)
            {
                const auto ext = external.find(callee);
                if (ext == external.end())
                    continue;
                sites |= ext->second.reads;
                local.writes |= ext->second.writes;
                const Sets& inner = closure[callee];
                for (NodeID key : inner.reads)
                    if (key >= keyOffset)
                        local.reads.set(key);
                local.adds |= inner.adds;
            }
        }
    };
    // Conflict edges (i<j) of a list given each component's sets.
    const auto conflictPreds = [](const std::vector<Sets>& all)
    {
        const std::uint32_t n = static_cast<std::uint32_t>(all.size());
        std::vector<std::vector<std::uint32_t>> preds(n);
        Map<NodeID, std::uint32_t> lastWriter;
        Map<NodeID, std::vector<std::uint32_t>> readers;
        // Field-set keys: every walk follows every earlier creation of its
        // key and every creation follows every earlier walk.
        Map<NodeID, std::vector<std::uint32_t>> keyAdders, keyReaders;
        std::vector<std::uint32_t> mark(n, UINT32_MAX);
        for (std::uint32_t j = 0; j < n; ++j)
        {
            const auto depend = [&](std::uint32_t i)
            {
                if (i != j && mark[i] != j)
                {
                    mark[i] = j;
                    preds[j].push_back(i);
                }
            };
            for (NodeID key : all[j].reads)
            {
                if (key >= keyOffset)
                {
                    if (const auto a = keyAdders.find(key); a != keyAdders.end())
                        for (std::uint32_t i : a->second)
                            depend(i);
                    continue;
                }
                if (const auto w = lastWriter.find(key); w != lastWriter.end())
                    depend(w->second);
            }
            for (NodeID key : all[j].adds)
                if (const auto r = keyReaders.find(key); r != keyReaders.end())
                    for (std::uint32_t i : r->second)
                        depend(i);
            for (NodeID key : all[j].writes)
            {
                if (const auto w = lastWriter.find(key); w != lastWriter.end())
                    depend(w->second);
                if (const auto r = readers.find(key); r != readers.end())
                    for (std::uint32_t i : r->second)
                        depend(i);
            }
            for (NodeID key : all[j].writes)
            {
                lastWriter[key] = j;
                readers[key].clear();
            }
            for (NodeID key : all[j].reads)
            {
                if (key >= keyOffset)
                    keyReaders[key].push_back(j);
                else if (!all[j].writes.test(key))
                    readers[key].push_back(j);
            }
            for (NodeID key : all[j].adds)
                keyAdders[key].push_back(j);
        }
        return preds;
    };

    const auto componentSets = [&](const ICFGWTOComp* comp)
    {
        std::vector<const ICFGNode*> nodes;
        collectNodes(comp, nodes);
        Sets sets;
        for (const ICFGNode* node : nodes)
        {
            sets.reads |= nodeSets[node].reads;
            sets.writes |= nodeSets[node].writes;
            sets.adds |= nodeSets[node].adds;
            const auto targets = callees.find(node);
            if (targets == callees.end())
                continue;
            for (const FunObjVar* callee : targets->second)
            {
                const auto other = closure.find(callee);
                if (other == closure.end())
                    continue;
                sets.reads |= other->second.reads;
                sets.writes |= other->second.writes;
                sets.adds |= other->second.adds;
            }
        }
        return sets;
    };

    std::uint64_t lists = 0, components = 0, edges = 0, depth = 0;
    static const bool debug = std::getenv("AE_PRE_DEBUG") != nullptr;
    const auto build = [&](const void* owner, const std::vector<const ICFGWTOComp*>& comps)
    {
        PreList& list = preLists_[owner];
        list.comps = comps;
        const std::uint32_t n = static_cast<std::uint32_t>(comps.size());
        list.dag.n = n;
        list.dag.succ.assign(n, {});
        list.dag.indeg.assign(n, 0);
        std::vector<Sets> all(n);
        for (std::uint32_t j = 0; j < n; ++j)
            all[j] = componentSets(comps[j]);
        const auto preds = conflictPreds(all);
        list.keyReads.assign(n, {});
        list.keyAdds.assign(n, {});
        for (std::uint32_t j = 0; j < n; ++j)
        {
            for (NodeID key : all[j].reads)
                if (key >= keyOffset)
                    list.keyReads[j].set(key);
            list.keyAdds[j] = all[j].adds;
            static const char* explain = std::getenv("AE_PRE_EXPLAIN");
            if (explain)
            {
                const auto nodeOf = [](const ICFGWTOComp* c)
                {
                    const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(c);
                    return single ? single->getICFGNode()
                           : SVFUtil::cast<ICFGCycleWTO>(c)->head()->getICFGNode();
                };
                const ICFGNode* here = nodeOf(comps[j]);
                if (here->getFun() && here->getFun()->getName() == explain)
                    for (std::uint32_t i : preds[j])
                    {
                        const Sets& before = all[i];
                        NodeBS raw = before.writes & all[j].reads;
                        NodeBS war = before.reads & all[j].writes;
                        NodeBS waw = before.writes & all[j].writes;
                        NodeBS key = (before.adds & all[j].reads) | (before.reads & all[j].adds);
                        const auto first = [](const NodeBS& bs) { return bs.empty() ? -1 : (int)*bs.begin(); };
                        std::fprintf(stderr, "AE_PRE_EDGE %u(%u) -> %u(%u) raw=%d(%u) war=%d(%u) waw=%d(%u) key=%d(%u)\n",
                                     i, nodeOf(comps[i])->getId(), j, here->getId(),
                                     first(raw), raw.count(), first(war), war.count(), first(waw), waw.count(),
                                     first(key), key.count());
                        const auto name = [&](NodeID k) -> std::string
                        {
                            if (k == keyAll()) return "ALL";
                            if (k == keyAny()) return "ANY";
                            const SVFVar* var = svfir->getSVFVar(k - keyOffset - 2);
                            return var->getName().empty() ? std::to_string(var->getId()) : var->getName();
                        };
                        for (NodeID k : before.adds & all[j].reads)
                            std::fprintf(stderr, "  key add-then-read %s\n", name(k).c_str());
                        for (NodeID k : before.reads & all[j].adds)
                            std::fprintf(stderr, "  key read-then-add %s\n", name(k).c_str());
                    }
            }
            for (std::uint32_t i : preds[j])
            {
                list.dag.succ[i].push_back(j);
                ++list.dag.indeg[j];
            }
            list.dag.edges += preds[j].size();
        }
        if (span)
        {
            std::vector<Sets> local(n), combined(n);
            for (std::uint32_t j = 0; j < n; ++j)
            {
                NodeBS sites;
                altSets(comps[j], local[j], sites);
                combined[j] = local[j];
                combined[j].reads |= sites;
            }
            const auto localPreds = conflictPreds(local);
            const auto combinedPreds = conflictPreds(combined);
            list.dag.succLocal.assign(n, {});
            list.dag.succStart.assign(n, {});
            for (std::uint32_t j = 0; j < n; ++j)
            {
                for (std::uint32_t i : localPreds[j])
                    list.dag.succLocal[i].push_back(j);
                for (std::uint32_t i : combinedPreds[j])
                    if (std::find(localPreds[j].begin(), localPreds[j].end(), i) == localPreds[j].end())
                        list.dag.succStart[i].push_back(j);
            }
        }
        // Longest chain of the DAG, in components.
        std::vector<std::uint32_t> level(n, 1);
        std::uint32_t longest = n ? 1 : 0;
        for (std::uint32_t i = 0; i < n; ++i)
            for (std::uint32_t j : list.dag.succ[i])
            {
                level[j] = std::max(level[j], level[i] + 1);
                longest = std::max(longest, level[j]);
            }
        if (debug && n > 1)
        {
            const ICFGWTOComp* first = comps.front();
            const auto* singleton = SVFUtil::dyn_cast<ICFGSingletonWTO>(first);
            const ICFGNode* node = singleton ? singleton->getICFGNode()
                                   : SVFUtil::cast<ICFGCycleWTO>(first)->head()->getICFGNode();
            std::fprintf(stderr, "AE_PRE_LIST fun=%s n=%u edges=%llu longest=%u\n",
                         node->getFun() ? node->getFun()->getName().c_str() : "?", n,
                         (unsigned long long)list.dag.edges, longest);
        }
        ++lists;
        components += n;
        edges += list.dag.edges;
        depth += longest;
    };
    for (const auto& [fun, wto] : funcToWTO)
    {
        std::vector<const ICFGWTOComp*> top(wto->getWTOComponents().begin(),
                                            wto->getWTOComponents().end());
        build(fun, top);
        std::vector<const ICFGCycleWTO*> cycles;
        for (const ICFGWTOComp* comp : top)
            collectCycles(comp, cycles);
        for (const ICFGCycleWTO* cycle : cycles)
        {
            std::vector<const ICFGWTOComp*> body(cycle->getWTOComponents().begin(),
                                                 cycle->getWTOComponents().end());
            build(cycle, body);
        }
    }
    const double seconds =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::fprintf(stderr, "AE_PRE_SCHEDULE lists=%llu components=%llu edges=%llu longest_sum=%llu seconds=%.3f\n",
                 (unsigned long long)lists, (unsigned long long)components,
                 (unsigned long long)edges, (unsigned long long)depth, seconds);
}
