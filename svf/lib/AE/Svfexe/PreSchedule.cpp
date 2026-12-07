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
#include "Util/SVFUtil.h"

#include <algorithm>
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
};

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
    // Lazily computed engine values are filled before the phase.
    if (RelationalOptions::HostedArgv())
        (void)hostedArgvStrings();
    const auto& funcToWTO = preAnalysis->getFuncToWTO();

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
                if (const auto w = lastWriter.find(key); w != lastWriter.end())
                    depend(w->second);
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
                if (!all[j].writes.test(key))
                    readers[key].push_back(j);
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
        Map<NodeID, std::uint32_t> lastWriter;
        Map<NodeID, std::vector<std::uint32_t>> readers;
        std::vector<std::uint32_t> mark(n, UINT32_MAX);
        for (std::uint32_t j = 0; j < n; ++j)
        {
            const Sets sets = componentSets(comps[j]);
            std::vector<std::uint32_t> preds;
            const auto depend = [&](std::uint32_t i)
            {
                if (i != j && mark[i] != j)
                {
                    mark[i] = j;
                    preds.push_back(i);
                }
            };
            for (NodeID key : sets.reads)
                if (const auto w = lastWriter.find(key); w != lastWriter.end())
                    depend(w->second);
            for (NodeID key : sets.writes)
            {
                if (const auto w = lastWriter.find(key); w != lastWriter.end())
                    depend(w->second);
                if (const auto r = readers.find(key); r != readers.end())
                    for (std::uint32_t i : r->second)
                        depend(i);
            }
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
                    for (std::uint32_t i : preds)
                    {
                        const Sets before = componentSets(comps[i]);
                        NodeBS raw = before.writes & sets.reads;
                        NodeBS war = before.reads & sets.writes;
                        NodeBS waw = before.writes & sets.writes;
                        const auto first = [](const NodeBS& bs) { return bs.empty() ? -1 : (int)*bs.begin(); };
                        std::fprintf(stderr, "AE_PRE_EDGE %u(%u) -> %u(%u) raw=%d(%u) war=%d(%u) waw=%d(%u)\n",
                                     i, nodeOf(comps[i])->getId(), j, here->getId(),
                                     first(raw), raw.count(), first(war), war.count(), first(waw), waw.count());
                    }
            }
            for (std::uint32_t i : preds)
            {
                list.dag.succ[i].push_back(j);
                ++list.dag.indeg[j];
            }
            list.dag.edges += preds.size();
            for (NodeID key : sets.writes)
            {
                lastWriter[key] = j;
                readers[key].clear();
            }
            for (NodeID key : sets.reads)
                if (!sets.writes.test(key))
                    readers[key].push_back(j);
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
