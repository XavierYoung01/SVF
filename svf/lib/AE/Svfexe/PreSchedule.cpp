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
#include "AE/Svfexe/ReadCheck.h"
#include "AE/Svfexe/PreRuntime.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/CallGraph.h"
#include "Graphs/ICFG.h"
#include "Util/ExtAPI.h"
#include "Util/SVFUtil.h"

#include <algorithm>
#include <array>
#include <functional>
#include <unordered_map>
#include <set>
#include <map>
#include <mutex>
#include <atomic>
#include <fstream>
#include <sstream>
#include <string>
#include <tuple>
#include <chrono>
#include <cstdlib>
#include <cstdio>
#include <execinfo.h>

using namespace SVF;

std::atomic<std::uint64_t>& exactVisits();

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

// AE_PRE_ACCESS_CHECK (Boss #6413, RUNTIME-REVIEW.md condition 1).
namespace
{
struct AccessFrame
{
    const NodeBS* reads;
    const NodeBS* writes;
    std::size_t rep;
};
thread_local std::vector<AccessFrame> accessStack;
std::atomic<std::uint64_t> accessChecks{0}, accessUntasked{0}, accessBoundary{0}, accessMisses{0};
// D-073 step A (Boss #6669): accesses an enclosing task's sets do not cover (a call task's, from inside its callee).
std::atomic<std::uint64_t> accessEnclosingMisses{0};
const ICFG* accessIcfg = nullptr;
bool accessCount = false;
bool accessEnclosingStrict = false; // AE_PRE_ACCESS_CHECK=enclosing: count inner misses, abort on enclosing ones
} // namespace

bool pre::accessOn = false;
bool pre::tablesFrozen = false;

namespace
{
std::atomic<std::uint64_t> frozenGrowth{0};
}

std::uint64_t pre::grewAfterFreezeCount()
{
    return frozenGrowth.load();
}

void pre::grewAfterFreeze(const char* table, std::size_t id)
{
    const std::uint64_t n = frozenGrowth.fetch_add(1, std::memory_order_relaxed);
    static const bool strict = std::getenv("AE_DEP_STRICT") != nullptr;
    if (n < 20 || strict)
        std::fprintf(stderr, "AE_DEP_FROZEN_GROWTH table=%s object=%zu\n", table, id);
    if (strict)
    {
        std::fprintf(stderr, "AE_DEP_STRICT: %s grew after the pre-phase registration (object %zu)\n", table, id);
        std::abort();
    }
}

void pre::accessPush(const void* reads, const void* writes, std::size_t rep)
{
    accessStack.push_back(AccessFrame{static_cast<const NodeBS*>(reads), static_cast<const NodeBS*>(writes), rep});
}

void pre::accessPop()
{
    accessStack.pop_back();
}

void pre::accessSlow(std::size_t node, bool write, bool frame)
{
    if (!inPhase())
        return;
    accessChecks.fetch_add(1, std::memory_order_relaxed);
    if (accessStack.empty())
    {
        // Outside every task: the root's own handling before and after its list runs, alone.
        accessUntasked.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    const AccessFrame& top = accessStack.back();
    const auto funAt = [](std::size_t id) { return id < ovl::funOf.size() ? ovl::funOf[id] : -1; };
    const NodeID id = static_cast<NodeID>(node);
    const auto covers = [&](const AccessFrame& f)
    {
        return f.writes->testShared(id) || (!write && f.reads->testShared(id));
    };
    // Enclosing tasks (a call task and the tasks around it in the caller's lists) must cover what the tasks nested
    // in them touch outside the activations they start: every shared slot, and the slots of their own function's
    // activation. A node of an overlay function belongs to its activation even in a table without frames.
    // Their DAGs order the access only through their own sets.
    const bool privateSlot = frame || funAt(node) >= 0;
    for (std::size_t level = 0; level + 1 < accessStack.size(); ++level)
    {
        const AccessFrame& outer = accessStack[level];
        if (privateSlot && funAt(node) != funAt(outer.rep))
            continue;
        if (covers(outer))
            continue;
        const std::uint64_t miss = accessEnclosingMisses.fetch_add(1, std::memory_order_relaxed);
        if (accessCount && miss >= 50)
            continue;
        const ICFGNode* n = accessIcfg ? accessIcfg->getICFGNode(id) : nullptr;
        const ICFGNode* t = accessIcfg ? accessIcfg->getICFGNode(static_cast<NodeID>(outer.rep)) : nullptr;
        std::fprintf(stderr, "AE_PRE_ACCESS_MISS_ENCLOSING %s of node %zu%s outside the sets of enclosing task %zu "
                     "(level %zu of %zu)\n  node: %s\n  task: %s\n", write ? "write" : "read", node,
                     frame ? " (frame)" : "", outer.rep, level, accessStack.size(),
                     n ? (std::string(n->getFun() ? n->getFun()->getName() : "-") + ": " + n->toString().substr(0, 140)).c_str() : "?",
                     t ? (std::string(t->getFun() ? t->getFun()->getName() : "-") + ": " + t->toString().substr(0, 140)).c_str() : "?");
        if (std::getenv("AE_PRE_ACCESS_BT"))
        {
            void* frames[16];
            const int depth = backtrace(frames, 16);
            std::fflush(stderr);
            if (depth > 1)
                backtrace_symbols_fd(frames + 1, depth - 1, 2);
        }
        if (!accessCount || accessEnclosingStrict)
            std::abort();
    }
    if (frame)
    {
        // A slot of an activation frame touched by a task of another function: the call's own handling before and
        // after the callee's list runs, which the activation owns alone (AE_OVL_STRICT checks the lookup).
        if (funAt(node) != funAt(top.rep))
        {
            accessBoundary.fetch_add(1, std::memory_order_relaxed);
            return;
        }
    }
    if (covers(top))
        return;
    const std::uint64_t miss = accessMisses.fetch_add(1, std::memory_order_relaxed);
    if (accessCount && miss >= 50)
        return;
    const auto describe = [](std::size_t id)
    {
        const ICFGNode* n = accessIcfg ? accessIcfg->getICFGNode(static_cast<NodeID>(id)) : nullptr;
        if (!n)
            return std::string("?");
        return std::string(n->getFun() ? n->getFun()->getName() : std::string("-")) + ": " +
               n->toString().substr(0, 140);
    };
    std::fprintf(stderr, "AE_PRE_ACCESS_MISS %s of node %zu%s outside the sets of task %zu (depth %zu)\n  node: %s\n  task: %s\n",
                 write ? "write" : "read", node, frame ? " (frame)" : "", top.rep, accessStack.size(),
                 describe(node).c_str(), describe(top.rep).c_str());
    // AE_PRE_ACCESS_BT=1 (diagnostic): the reading site, to name the state an undeclared access touches (#6472).
    static const bool bt = std::getenv("AE_PRE_ACCESS_BT") != nullptr;
    if (bt)
    {
        void* frames[12];
        const int n = backtrace(frames, 12);
        std::fflush(stderr);
        if (n > 2)
            backtrace_symbols_fd(frames + 2, n - 2, 2);
    }
    if (!accessCount)
        std::abort();
}

AbstractInterpretation::AccessScope::AccessScope(const PreList& list, std::uint32_t index)
{
    if (!pre::accessOn || index >= list.reads.size())
        return;
    const ICFGWTOComp* comp = list.comps[index];
    const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp);
    const ICFGNode* rep = single ? single->getICFGNode() : SVFUtil::cast<ICFGCycleWTO>(comp)->head()->getICFGNode();
    pre::accessPush(&list.reads[index], &list.writes[index], rep->getId());
    pushed = true;
}

AbstractInterpretation::AccessScope::~AccessScope()
{
    if (pushed)
        pre::accessPop();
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

namespace census
{
// Sequential only (AE_PRE_THREADS unset): one stack of activations.
bool on = false;
std::vector<std::uint64_t> computedBy, coveredBy; // by ICFG node id
std::vector<NodeID> topCycle;                     // head id + 1, 0 outside cycles
std::uint64_t nextId = 0, activations = 0, recursiveActivations = 0, maxDepth = 0;
// Scope markers: every worker sets them (census on or off), so they are
// per thread; the census reads them only when on (sequential).
thread_local const ICFGNode* current = nullptr;
thread_local bool key = false;
thread_local bool detector = false;
struct Act
{
    std::uint64_t id;
    const FunObjVar* fun;
    bool recursive;
    std::vector<std::uint64_t> children;
    std::map<std::tuple<NodeID, NodeID, int>, std::uint64_t> pending;
    std::uint64_t context;
    std::vector<std::pair<NodeID, bool>> retOlder; // ret node, exit from the same context
    const ICFGNode* site;                          // the activating call site (C1)
};
std::vector<std::uint64_t> actContext; // by activation id
std::uint64_t retSameRecomputed = 0, retSameKept = 0, retForeignRecomputed = 0,
              retForeignKept = 0;
std::uint64_t mix(std::uint64_t hash, std::uint64_t value)
{
    return (hash ^ (value + 0x9e3779b97f4a7c15ULL + (hash << 6) + (hash >> 2))) * 1099511628211ULL;
}
std::vector<Act> stack;
std::unordered_map<NodeID, std::pair<std::uint64_t, std::set<NodeID>>> carried;
// Values written into another function's node (a caller's actuals, the
// root's arguments) belong to that function's next activation.
std::unordered_map<NodeID, std::set<NodeID>> crossWritten;
enum Same { Memo, I, II, III, Nested, SameClasses };
enum Out { Entry, Ret, FlowOther, Route, Arm, Value, Detector, Key, Global, OutKinds };
enum OutClass { Child, Deeper, Ancestor, Older, Never, Memo_, OutClasses };
std::uint64_t same[5][SameClasses] = {}, sameDistinct[5][SameClasses] = {};
std::uint64_t out[OutKinds][OutClasses] = {};
std::uint64_t retOlderCallCovered = 0, retOlderCallComputed = 0, retOlderOther = 0;
std::uint64_t recursiveReads = 0, carryReads = 0, carryMerges = 0, readerMismatch = 0, fresh = 0;
std::set<std::pair<NodeID, NodeID>> carryDistinct;
std::uint64_t examples = 0;
// C1 (Room #2005, #2010): reads inside a callee activation that go through a
// call site, split by whether it is the activating one; returns whose callee
// exit another call site's activation computed; routes from another function
// into a callee body past its entry.
thread_local const ICFGNode* via = nullptr; // the call site whose actual a CallPE reads
std::uint64_t crossSite[OutKinds] = {}, sameSite[OutKinds] = {};
std::uint64_t retCross[OutClasses] = {}, retSame[OutClasses] = {}, routeBody[OutClasses] = {};
std::uint64_t crossShown = 0;
const char* kindName[] = {"flow", "route", "arm", "value", "key"};
const char* outName[] = {"entry", "ret", "flow_other", "route", "arm", "value", "detector", "key", "global"};
const char* outClassName[] = {"child", "deeper", "ancestor", "older", "never", "memo"};

std::uint64_t& slot(std::vector<std::uint64_t>& table, NodeID id)
{
    if (table.size() <= id)
        table.resize(id + 1, 0);
    return table[id];
}
ICFG* graph = nullptr;
const FunObjVar* icfgNodeFun(NodeID id)
{
    return graph->getICFGNode(id)->getFun();
}
NodeID top(NodeID id)
{
    return id < topCycle.size() ? topCycle[id] : 0;
}
} // namespace census

bool AbstractInterpretation::preCensusOn()
{
    return census::on;
}

void AbstractInterpretation::preCensusPrepare()
{
    if (!std::getenv("AE_ACT_CENSUS"))
        return;
    if (std::getenv("AE_PRE_THREADS"))
    {
        SVFUtil::errs() << "AE_ACT_CENSUS: sequential runs only (unset AE_PRE_THREADS)\n";
        std::abort();
    }
    census::on = true;
    census::graph = icfg;
    census::topCycle.assign(icfg->getTotalNodeNum() + 1, 0);
    for (const auto& [fun, wto] : preAnalysis->getFuncToWTO())
    {
        (void)fun;
        for (const ICFGWTOComp* comp : wto->getWTOComponents())
            if (const auto* cycle = SVFUtil::dyn_cast<ICFGCycleWTO>(comp))
            {
                std::vector<const ICFGNode*> inside;
                collectNodes(cycle, inside);
                for (const ICFGNode* member : inside)
                {
                    if (census::topCycle.size() <= member->getId())
                        census::topCycle.resize(member->getId() + 1, 0);
                    census::topCycle[member->getId()] = cycle->head()->getICFGNode()->getId() + 1;
                }
            }
    }
}

AbstractInterpretation::CensusDetector::CensusDetector() : saved(census::detector)
{
    census::detector = true;
}

AbstractInterpretation::CensusDetector::~CensusDetector()
{
    census::detector = saved;
}

AbstractInterpretation::CensusKey::CensusKey() : saved(census::key)
{
    census::key = true;
}

AbstractInterpretation::CensusKey::~CensusKey()
{
    census::key = saved;
}

AbstractInterpretation::CensusScope::CensusScope(const FunObjVar* fun, bool recursive,
        const std::vector<const CallICFGNode*>& context)
    : active(census::on), savedAt(census::current)
{
    if (!active)
        return;
    census::current = nullptr;
    const std::uint64_t id = ++census::nextId;
    if (!census::stack.empty())
        census::stack.back().children.push_back(id);
    std::uint64_t hash = 1469598103934665603ULL;
    for (const CallICFGNode* call : context)
        hash = census::mix(hash, call ? call->getId() + 1 : 0);
    if (census::actContext.size() <= id)
        census::actContext.resize(id + 1, 0);
    census::actContext[id] = hash;
    census::stack.push_back(census::Act{id, fun, recursive, {}, {}, hash, {},
                                        context.empty() ? nullptr : context.back()});
    ++census::activations;
    census::recursiveActivations += recursive;
    census::maxDepth = std::max<std::uint64_t>(census::maxDepth, census::stack.size());
}

AbstractInterpretation::CensusScope::~CensusScope()
{
    if (!active)
        return;
    census::Act& act = census::stack.back();
    for (const auto& [key, count] : act.pending)
    {
        const auto [source, reader, kind] = key;
        int cls = census::I;
        if (source < census::computedBy.size() && census::computedBy[source] == act.id)
            cls = census::top(source) && census::top(source) == census::top(reader)
                  ? census::II : census::III;
        census::same[kind][cls] += count;
        ++census::sameDistinct[kind][cls];
        if ((cls == census::III || (cls == census::I && std::getenv("AE_ACT_EMPTY"))) &&
                census::examples < 40 && std::getenv("AE_ACT_CENSUS_VERBOSE"))
        {
            ++census::examples;
            std::fprintf(stderr, "AE_ACT_CENSUS_%s fun=%s kind=%s reader=%u source=%u count=%llu by=%llu act=%llu\n",
                         cls == census::III ? "III" : "I", act.fun->getName().c_str(),
                         census::kindName[kind], reader, source, (unsigned long long)count,
                         (unsigned long long)(source < census::computedBy.size() ? census::computedBy[source] : 0),
                         (unsigned long long)act.id);
        }
    }
    for (const auto& [ret, same] : act.retOlder)
    {
        const bool recomputed = ret < census::computedBy.size() && census::computedBy[ret] == act.id;
        (same ? (recomputed ? census::retSameRecomputed : census::retSameKept)
         : (recomputed ? census::retForeignRecomputed : census::retForeignKept))++;
    }
    for (auto it = census::carried.begin(); it != census::carried.end();)
        it = it->second.first == act.id ? census::carried.erase(it) : std::next(it);
    for (auto it = census::crossWritten.begin(); it != census::crossWritten.end();)
        it = census::icfgNodeFun(it->first) == act.fun ? census::crossWritten.erase(it) : std::next(it);
    census::stack.pop_back();
    census::current = savedAt;
}

AbstractInterpretation::CensusVia::CensusVia(const ICFGNode* site) : saved(census::via)
{
    census::via = site;
}

AbstractInterpretation::CensusVia::~CensusVia()
{
    census::via = saved;
}

AbstractInterpretation::CensusAt::CensusAt(const ICFGNode* node) : saved(census::current)
{
    census::current = node;
}

AbstractInterpretation::CensusAt::~CensusAt()
{
    census::current = saved;
}

void AbstractInterpretation::preCensusComputed(const ICFGNode* node)
{
    if (census::on && !census::stack.empty())
        census::slot(census::computedBy, node->getId()) = census::stack.back().id;
}

void AbstractInterpretation::preCensusCovered(const ICFGWTOComp* comp)
{
    if (!census::on || census::stack.empty())
        return;
    std::vector<const ICFGNode*> nodes;
    collectNodes(comp, nodes);
    for (const ICFGNode* node : nodes)
        census::slot(census::coveredBy, node->getId()) = census::stack.back().id;
}

void AbstractInterpretation::preCensusCarry(const ICFGNode* node, const std::vector<NodeID>& vars)
{
    if (!census::on || census::stack.empty() || vars.empty())
        return;
    const std::uint64_t act = census::stack.back().id;
    if (node->getId() < census::computedBy.size() && census::computedBy[node->getId()] == act)
        return;
    auto& entry = census::carried[node->getId()];
    entry.first = act;
    entry.second = std::set<NodeID>(vars.begin(), vars.end());
    const auto cross = census::crossWritten.find(node->getId());
    if (cross != census::crossWritten.end())
        for (NodeID var : cross->second)
            entry.second.erase(var);
    census::carryMerges += !entry.second.empty();
}

void AbstractInterpretation::preCensusWrite(const ValVar* var, const ICFGNode* node)
{
    if (!census::on)
        return;
    if (census::stack.empty() || census::stack.back().fun != node->getFun())
    {
        census::crossWritten[node->getId()].insert(var->getId());
        return;
    }
    const auto found = census::carried.find(node->getId());
    if (found != census::carried.end() && found->second.first == census::stack.back().id)
        found->second.second.erase(var->getId());
}

void AbstractInterpretation::preCensusValue(const ValVar* var, const ICFGNode* reader,
                                           const ICFGNode* source) const
{
    if (!census::on || census::stack.empty() || !hasAbsState(source))
        return;
    const auto found = census::carried.find(source->getId());
    const std::uint64_t act = census::stack.back().id;
    if (found != census::carried.end() && found->second.first == act &&
            source->getId() < census::computedBy.size() &&
            census::computedBy[source->getId()] == act && found->second.second.count(var->getId()))
    {
        ++census::carryReads;
        if (census::carryDistinct.emplace(source->getId(), var->getId()).second &&
                census::carryDistinct.size() <= 30 && std::getenv("AE_ACT_CENSUS_VERBOSE"))
        {
            std::string info = source->toString();
            std::replace(info.begin(), info.end(), '\n', ' ');
            std::fprintf(stderr, "AE_ACT_CENSUS_CARRY var=%u (%s) at %s\n", var->getId(),
                         var->toString().substr(0, 80).c_str(), info.substr(0, 140).c_str());
        }
    }
    preCensusRead(reader, source, census::key ? CensusRead::Key : CensusRead::Value);
}

void AbstractInterpretation::preCensusRead(const ICFGNode* reader, const ICFGNode* source,
                                          CensusRead kind) const
{
    if (!census::on || census::stack.empty() || !hasAbsState(source))
        return;
    if (census::current)
        reader = census::current;
    census::Act& act = census::stack.back();
    if (act.recursive)
    {
        ++census::recursiveReads;
        return;
    }
    if (reader->getFun() != act.fun)
        ++census::readerMismatch;
    const NodeID id = source->getId();
    std::uint64_t by = id < census::computedBy.size() ? census::computedBy[id] : 0;
    // Overlays: the producer recorded in the frame the engine read (the
    // activation's own frame, a record, or a put-back copy of an older run).
    ovl::Frame* frame = ovl::on ? ovl::resolve(id) : nullptr;
    if (frame)
        by = ovl::producerAt(frame, id);
    const int k = static_cast<int>(kind);
    if (source->getFun() == act.fun)
    {
        if (by == act.id)
        {
            ++census::fresh;
            return;
        }
        if (frame)
        {
            // The activation's frame holds its own tables and put-backs only.
            ++census::same[k][census::Memo];
            ++census::sameDistinct[k][census::Memo];
            return;
        }
        if (id < census::coveredBy.size() && census::coveredBy[id] == act.id)
        {
            ++census::same[k][census::Memo];
            ++census::sameDistinct[k][census::Memo];
            return;
        }
        if (by > act.id)
        {
            ++census::same[k][census::Nested];
            return;
        }
        ++act.pending[{id, reader->getId(), k}];
        return;
    }
    int o = census::Global;
    if (source->getFun())
        o = kind == CensusRead::Flow
            ? (SVFUtil::isa<FunEntryICFGNode>(reader) ? census::Entry
               : SVFUtil::isa<RetICFGNode>(reader) ? census::Ret : census::FlowOther)
            : kind == CensusRead::Route ? census::Route
            : kind == CensusRead::Arm ? census::Arm
            : kind == CensusRead::Key ? census::Key
            : census::detector ? census::Detector : census::Value;
    int c = census::Never;
    const std::uint64_t covered = frame ? 0 : id < census::coveredBy.size() ? census::coveredBy[id] : 0;
    const auto onStack = [&](std::uint64_t which)
    {
        return std::any_of(census::stack.begin(), census::stack.end(),
                           [&](const census::Act& a) { return a.id == which; });
    };
    if (covered > by && covered > act.id)
        c = census::Memo_;
    // A memo hit of an activation on the stack put the node back: its state
    // belongs to that activation.
    else if (covered > by && onStack(covered))
        c = census::Ancestor;
    else if (by > act.id)
        c = std::find(act.children.begin(), act.children.end(), by) != act.children.end()
            ? census::Child : census::Deeper;
    else if (by)
        c = onStack(by) ? census::Ancestor : census::Older;
    ++census::out[o][c];
    const ICFGNode* site = census::via;
    if (!site && (kind == CensusRead::Flow || kind == CensusRead::Route) &&
            SVFUtil::isa<FunEntryICFGNode>(reader) && SVFUtil::isa<CallICFGNode>(source))
        site = source;
    if (site && act.site)
    {
        ++(site == act.site ? census::sameSite : census::crossSite)[o];
        if (site != act.site && census::crossShown < 8 && std::getenv("AE_ACT_CENSUS_VERBOSE"))
        {
            ++census::crossShown;
            std::fprintf(stderr, "AE_ACT_CENSUS_C1 cross kind=%s fun=%s site=%u active=%u source=%u\n",
                         census::outName[o], act.fun->getName().c_str(), site->getId(),
                         act.site->getId(), source->getId());
        }
    }
    // A return site's state and routes come from the callee activation that
    // this call site ran; anything else in the caller's body from another
    // function is a direct route past the callee entry.
    if ((o == census::Ret || o == census::Route || o == census::Value || o == census::Key) &&
            SVFUtil::isa<RetICFGNode>(reader))
    {
        const NodeID call = SVFUtil::cast<RetICFGNode>(reader)->getCallICFGNode()->getId();
        const bool same = by && by < census::actContext.size() &&
                          census::actContext[by] == census::mix(act.context, call + 1);
        ++(same ? census::retSame : census::retCross)[c];
    }
    else if (o == census::Route && !SVFUtil::isa<FunEntryICFGNode>(reader))
        ++census::routeBody[c];
    if (o == census::Ret && c == census::Older)
    {
        const NodeID call = SVFUtil::cast<RetICFGNode>(reader)->getCallICFGNode()->getId();
        if (call < census::coveredBy.size() && census::coveredBy[call] == act.id)
        {
            ++census::retOlderCallCovered;
            const bool same = by < census::actContext.size() &&
                              census::actContext[by] == census::mix(act.context, call + 1);
            act.retOlder.emplace_back(reader->getId(), same);
        }
        else if (call < census::computedBy.size() && census::computedBy[call] == act.id)
        {
            ++census::retOlderCallComputed;
            if (census::retOlderCallComputed <= 6 && std::getenv("AE_ACT_CENSUS_VERBOSE"))
            {
                std::string info = source->toString();
                std::replace(info.begin(), info.end(), '\n', ' ');
                std::fprintf(stderr, "AE_ACT_CENSUS_RET fun=%s ret=%u call=%u children=%zu exit=[%s] by=%llu act=%llu\n",
                             act.fun->getName().c_str(), reader->getId(), call, act.children.size(),
                             info.substr(0, 120).c_str(), (unsigned long long)by,
                             (unsigned long long)act.id);
            }
        }
        else
            ++census::retOlderOther;
    }
    static std::uint64_t shown[census::OutKinds][census::OutClasses] = {};
    if ((c == census::Older || c == census::Deeper) && shown[o][c] < 4 &&
            std::getenv("AE_ACT_CENSUS_VERBOSE"))
    {
        ++shown[o][c];
        const auto brief = [](const ICFGNode* n)
        {
            std::string info = n->toString();
            std::replace(info.begin(), info.end(), '\n', ' ');
            return info.substr(0, 150);
        };
        std::fprintf(stderr, "AE_ACT_CENSUS_OUT kind=%s class=%s fun=%s reader=[%s] source=[%s]\n",
                     census::outName[o], census::outClassName[c], act.fun->getName().c_str(),
                     brief(reader).c_str(), brief(source).c_str());
    }
}

void AbstractInterpretation::preCensusReport() const
{
    if (!census::on)
        return;
    std::fprintf(stderr, "AE_ACT_CENSUS activations=%llu recursive=%llu max_depth=%llu fresh=%llu "
                 "recursive_reads=%llu reader_mismatch=%llu\n",
                 (unsigned long long)census::activations,
                 (unsigned long long)census::recursiveActivations,
                 (unsigned long long)census::maxDepth, (unsigned long long)census::fresh,
                 (unsigned long long)census::recursiveReads,
                 (unsigned long long)census::readerMismatch);
    std::uint64_t total[census::SameClasses] = {}, distinct[census::SameClasses] = {};
    for (int k = 0; k < 5; ++k)
    {
        std::fprintf(stderr, "AE_ACT_CENSUS same kind=%s memo=%llu i=%llu ii=%llu iii=%llu nested=%llu "
                     "(distinct memo=%llu i=%llu ii=%llu iii=%llu)\n", census::kindName[k],
                     (unsigned long long)census::same[k][census::Memo],
                     (unsigned long long)census::same[k][census::I],
                     (unsigned long long)census::same[k][census::II],
                     (unsigned long long)census::same[k][census::III],
                     (unsigned long long)census::same[k][census::Nested],
                     (unsigned long long)census::sameDistinct[k][census::Memo],
                     (unsigned long long)census::sameDistinct[k][census::I],
                     (unsigned long long)census::sameDistinct[k][census::II],
                     (unsigned long long)census::sameDistinct[k][census::III]);
        for (int c = 0; c < census::SameClasses; ++c)
        {
            total[c] += census::same[k][c];
            distinct[c] += census::sameDistinct[k][c];
        }
    }
    std::fprintf(stderr, "AE_ACT_CENSUS same total memo=%llu i=%llu ii=%llu iii=%llu nested=%llu "
                 "(distinct memo=%llu i=%llu ii=%llu iii=%llu) carry_merges=%llu carry_reads=%llu "
                 "carry_distinct=%zu\n",
                 (unsigned long long)total[census::Memo], (unsigned long long)total[census::I],
                 (unsigned long long)total[census::II], (unsigned long long)total[census::III],
                 (unsigned long long)total[census::Nested],
                 (unsigned long long)distinct[census::Memo], (unsigned long long)distinct[census::I],
                 (unsigned long long)distinct[census::II], (unsigned long long)distinct[census::III],
                 (unsigned long long)census::carryMerges, (unsigned long long)census::carryReads,
                 census::carryDistinct.size());
    std::fprintf(stderr, "AE_ACT_CENSUS ret_older call_covered=%llu call_computed=%llu other=%llu "
                 "same_context(ret recomputed=%llu kept=%llu) other_context(ret recomputed=%llu kept=%llu)\n",
                 (unsigned long long)census::retOlderCallCovered,
                 (unsigned long long)census::retOlderCallComputed,
                 (unsigned long long)census::retOlderOther,
                 (unsigned long long)census::retSameRecomputed,
                 (unsigned long long)census::retSameKept,
                 (unsigned long long)census::retForeignRecomputed,
                 (unsigned long long)census::retForeignKept);
    {
        std::string line = "AE_ACT_CENSUS_C1 cross_site";
        for (int o = 0; o < census::OutKinds; ++o)
            line += std::string(" ") + census::outName[o] + "=" + std::to_string(census::crossSite[o]);
        line += " same_site";
        for (int o = 0; o < census::OutKinds; ++o)
            line += std::string(" ") + census::outName[o] + "=" + std::to_string(census::sameSite[o]);
        const auto byClass = [&](const char* name, const std::uint64_t* counts)
        {
            line += std::string(" ") + name;
            for (int c = 0; c < census::OutClasses; ++c)
                line += std::string(" ") + census::outClassName[c] + "=" + std::to_string(counts[c]);
        };
        byClass("ret_cross", census::retCross);
        byClass("ret_same", census::retSame);
        byClass("route_body", census::routeBody);
        std::fprintf(stderr, "%s\n", line.c_str());
    }
    for (int o = 0; o < census::OutKinds; ++o)
    {
        std::string line = std::string("AE_ACT_CENSUS outside kind=") + census::outName[o];
        for (int c = 0; c < census::OutClasses; ++c)
            line += std::string(" ") + census::outClassName[c] + "=" +
                    std::to_string(census::out[o][c]);
        std::fprintf(stderr, "%s\n", line.c_str());
    }
}

namespace act
{
// Step 4: counters are atomic, the activation stack is per thread (a task
// installs its activation's, ActTaskScope), and the per-node vectors are
// sized before the phase; overlay nodes keep theirs in their frame.
using Counter = std::atomic<std::uint64_t>;
bool on = false, checked = false;
Counter nextId{0};
thread_local std::vector<std::uint64_t> stack;
std::vector<std::uint64_t> handledBy; // by ICFG node id
std::vector<std::uint64_t> lastRun;   // by component head id: activation of its last run (0: none)
Counter activations{0}, skippedRecursive{0}, retired{0}, memoPut{0},
        memoMismatch{0}, memoLive{0}, finishPut{0};
// Covered components' writes outside their own nodes (Room #1799, false Safe B).
Counter outsidePut{0}, outsideLive{0}, outsideNoState{0}, outsideNoRetired{0},
        outsideMismatch{0}, outsideRetSite{0};
Counter hitRefused{0};   // P1: hits turned into misses
Counter refusedAfterEmptyRun{0}, emptyRuns{0};
Counter hitCandidates{0}, forcedRefusals{0}; // AE_ACT_EMPTY_REFUSE_EVERY
Counter liveRefused{0}, hits{0};
// AE_MEMO_HEADS_ALL (diagnostic): live refusals by component head.
std::mutex liveByHeadMutex;
std::map<NodeID, std::pair<std::string, std::uint64_t>> liveByHead;
// AE_MEMO_CALL_PHASE: comparisons at calls whose verdict the result reset
// would flip from uncovered to covered, by call kind. Only direct calls to a
// function with a body are aligned; indirect calls set the result by the
// RetPE join, or Top for an external target, and stay unaligned.
Counter phaseConsidered{0}, phaseAligned{0}, phaseIndirect{0}, phaseIndirectExternal{0},
        phaseIndirectNoTargets{0}, phaseIndirectMulti{0}, phaseDirectExternal{0}, phaseNoValue{0},
        phaseNoTargetDefault{0};
// Memo check: uncovered comparisons whose recomputed state is covered once
// the cached state's initialized variables also admit the uninitialized case
// (only the init marks differ), and the rest.
Counter uncoveredInitOnly{0}, uncoveredOther{0}, uncoveredDefined{0}, uncoveredSupport{0};
// Bits the put-back has and the recomputation lacks (Reviewer #2919): defined
// bits by kind, and memory-support bits.
Counter extraResultRet{0}, extraResultFill{0}, extraResultOther{0}, extraOther{0}, extraSupportBits{0};
// Probes that missed only on the global layout generation or GEP-offset
// revision (AE_MEMO_COUNTER_MISSES).
Counter counterMissGep{0}, counterMissLayout{0}, counterMissBoth{0};
std::vector<std::uint8_t> lastRunEmpty; // by head id: the last run never reached the head
// AE_ACT_HIT_CASES (diagnostic): a hit whose memo run had the same parent
// activation as the current one (a loop in the caller) or another parent.
std::mutex parentMutex;
std::vector<std::uint64_t> parentOf;
Counter hitSameParent{0}, hitOtherParent{0}, hitRoot{0};
std::uint64_t lastRunOf(NodeID head)
{
    return head < lastRun.size() ? lastRun[head] : 0;
}
template <typename T>
T& slot(std::vector<T>& by, NodeID id)
{
    if (by.size() <= id)
    {
        if (pre::inPhase())
        {
            std::fprintf(stderr, "AE_ACT_EMPTY: node %u beyond the reserved slots\n", id);
            std::abort();
        }
        by.resize(id + 1, 0);
    }
    return by[id];
}
} // namespace act

namespace
{
std::mutex& actOutsideMutex()
{
    static std::mutex mutex;
    return mutex;
}
} // namespace

namespace SVF
{
namespace ovl
{
bool on = false;
bool strict = false;
std::vector<std::int32_t> funOf;
std::vector<std::uint32_t> localOf;
std::vector<std::uint32_t> funSize;
std::vector<std::uint32_t> exitLocal; // per overlay function: its exit node's local index
static std::uint32_t tableCount = 0;
static std::vector<void* (*)(std::size_t)> makes;
static std::vector<void (*)(void*)> drops;
static std::vector<void (*)(void*, std::size_t)> keeps;
static std::vector<void (*)(void*, void*, std::size_t)> shifts;
static std::vector<void* (*)(const void*, std::size_t)> copies; // exact memo: copy a slot out
static std::vector<void (*)(void*, std::size_t, const void*)> puts; // exact memo: put a copy back
static std::vector<void (*)(void*)> frees;                          // exact memo: free a copy
static std::vector<bool (*)(const void*, const void*)> sames;       // exact memo check: compare two copies
std::atomic<std::uint64_t> made{0}, live{0}, peak{0}, fallbacks{0}, viaReads{0}, prevTaken{0},
    recordsStored{0}, recordsMoved{0}, hitsFromPrev{0}, viaAbsent{0};
// Checks under AE_OVL_STRICT, one thread. The context of each head's latest run or hit, as
// C's global lastContexts would hold it, to count hits C's check also allows.
std::unordered_map<NodeID, summary::Cache::Context> shadowLast;
std::uint64_t hitsCContext = 0;
// A hit's put-back source must be the run that stored its memo input
// (review P1, #1760): checked in actCoveredOverlay under AE_OVL_STRICT.
std::atomic<std::uint64_t> inputRunMismatch{0};
std::atomic<std::uint64_t> memoStored{0};
std::atomic<std::uint64_t> splitOverlay{0}; // split hits served by a record moved from the previous activation
std::atomic<std::uint64_t> trimmedChildren{0}; // memory fix: callee frames trimmed when their caller's activation ended
std::atomic<std::uint64_t> touchedPut{0}; // item 6: hit nodes touched first (copied from the previous generation)

struct Frame
{
    std::int32_t fun = -1;
    Frame* parent = nullptr; // the frame below on the activation chain
    std::uint64_t id = 0;    // activation id
    std::vector<const CallICFGNode*> context;
    std::vector<void*> tables;
    std::vector<std::uint64_t> producer;                // per local node: activation that handled it
    // Item 6 (in-place frames): component head -> (activation of the run whose result the frame holds, activation
    // in which that result was last valid: the run itself, or a later activation whose memo hit carried it).
    std::unordered_map<NodeID, std::pair<std::uint64_t, std::uint64_t>> headRun;
    // Item 6: one frame per call string, reused by each activation from it. id is the current activation (run);
    // prevRun the previous one from this call string (0: none). A node's slots belong to the run in stamp; the
    // first write in a run moves them to prevTables (prevStamp). ownerRun: the owner frame's activation in which
    // this frame last ran or was carried by a hit (a return site reads it only within that activation).
    std::uint64_t prevRun = 0;
    std::uint64_t ownerRun = 0;
    std::uint64_t digestInput = 0; // AE_PRE_DIGEST_BY_INPUT (print-only): hash of the running activation's input
    std::vector<void*> prevTables;
    std::unique_ptr<std::atomic<std::uint64_t>[]> stamp, prevStamp;
    std::atomic<bool> busy{false}; // a live activation holds the frame (F2)
    std::unique_ptr<Frame> prev; // the previous activation from the same call site in the same caller activation
    std::map<std::pair<NodeID, std::int32_t>, std::unique_ptr<Frame>> records; // (call node, callee) -> finished activation
    std::unordered_map<NodeID, std::shared_ptr<void>> memo; // component head -> AbstractInterpretation::OvlMemo
    // Step 4: tasks of one activation run at once. headRun, records and memo
    // (here and in the previous activation's frame) change under this lock;
    // tables and producer are created by init and then index by node only.
    std::mutex mutex;
    void init(std::int32_t f);
    Frame()
    {
        const auto now = live.fetch_add(1) + 1;
        auto seen = peak.load();
        while (now > seen && !peak.compare_exchange_weak(seen, now)) {}
        made.fetch_add(1);
    }
    ~Frame()
    {
        for (std::size_t t = 0; t < tables.size(); ++t)
            if (tables[t])
                drops[t](tables[t]);
        for (std::size_t t = 0; t < prevTables.size(); ++t)
            if (prevTables[t])
                drops[t](prevTables[t]);
        live.fetch_sub(1);
    }
    /// Keep the exit node's tables only (a record kept for a return site).
    /// Item 6 memory fix (Boss #7198): an in-place frame whose owner's activation ended keeps only its exit, valid
    /// for its last run (a hit in the owner's next activation carries it to a return site, as the old trimmed
    /// record did). Its own children, previous generation, memo and head runs go; a later activation from the call
    /// string starts empty and cannot hit.
    void trimInPlace()
    {
        records.clear();
        headRun.clear();
        memo.clear();
        const std::uint32_t exit = exitLocal[fun];
        for (std::size_t t = 0; t < tables.size(); ++t)
        {
            if (tables[t])
                keeps[t](tables[t], exit);
            if (t < prevTables.size() && prevTables[t])
                keeps[t](prevTables[t], UINT32_MAX);
        }
        for (std::size_t i = 0; i < producer.size(); ++i)
        {
            prevStamp[i].store(0, std::memory_order_relaxed);
            if (i == exit)
                continue;
            producer[i] = 0;
            stamp[i].store(0, std::memory_order_relaxed);
        }
    }
    void trimToExit()
    {
        prev.reset();
        records.clear();
        headRun.clear();
        memo.clear();
        const std::uint32_t exit = exitLocal[fun];
        for (std::size_t t = 0; t < tables.size(); ++t)
            if (tables[t])
                keeps[t](tables[t], exit);
        for (std::size_t i = 0; i < producer.size(); ++i)
            if (i != exit)
                producer[i] = 0;
    }
};

void (*describe)(std::size_t node) = nullptr;
thread_local Frame* top = nullptr;
thread_local NodeID via = 0;        // 1 + the call node whose return site is being handled
thread_local Frame* forced = nullptr; // reads of forced->fun go to this frame (put-back)
thread_local Frame* prevGen = nullptr; // reads of this frame's nodes go to its previous generation (put-back)
// The engine's call string outside the parallel phase's tasks (callContext() without a task's ContextScope).
const std::vector<const CallICFGNode*>* baseContext = nullptr;
// Frames of calls whose caller has no frame (roots, recursive functions): keyed by the callee's full call string
// (call-site ids) and callee, so contexts never replace each other (Reviewer #6883).
static std::map<std::pair<std::vector<NodeID>, std::int32_t>, std::unique_ptr<Frame>> sharedRecords;
static std::mutex sharedRecordsMutex;
static std::vector<NodeID> contextIds(const std::vector<const CallICFGNode*>& context)
{
    std::vector<NodeID> ids;
    ids.reserve(context.size());
    for (const CallICFGNode* call : context)
        ids.push_back(call ? call->getId() : 0);
    return ids;
}

std::uint32_t registerTable(void* (*make)(std::size_t), void (*drop)(void*), void (*keep)(void*, std::size_t),
                            void (*shift)(void*, void*, std::size_t))
{
    makes.push_back(make);
    drops.push_back(drop);
    keeps.push_back(keep);
    shifts.push_back(shift);
    copies.push_back(nullptr);
    puts.push_back(nullptr);
    frees.push_back(nullptr);
    sames.push_back(nullptr);
    return tableCount++;
}

void registerSlotCopies(std::uint32_t table, void* (*copy)(const void*, std::size_t),
                        void (*put)(void*, std::size_t, const void*), void (*free)(void*),
                        bool (*same)(const void*, const void*))
{
    sames[table] = same;
    copies[table] = copy;
    puts[table] = put;
    frees[table] = free;
}

/// Exact memo (Boss #7315): copies of every table's slot at local node `local` written in the frame's current run
/// (all nullptr if the node was not written in it).
std::vector<void*> saveSlots(const Frame* frame, std::uint32_t local)
{
    std::vector<void*> saved(tableCount, nullptr);
    if (frame->stamp[local].load(std::memory_order_acquire) != frame->id)
        return saved;
    for (std::uint32_t t = 0; t < tableCount; ++t)
        saved[t] = copies[t](frame->tables[t], local);
    return saved;
}

/// Put saved slots back at local node `local` as written by the frame's current run.
void restoreSlots(Frame* frame, std::uint32_t local, const std::vector<void*>& saved)
{
    for (std::uint32_t t = 0; t < tableCount; ++t)
        puts[t](slotTable(frame, t, local, true), local, saved[t]);
}

/// Bit t set when table t's two saved slots differ.
std::uint32_t differingSlots(const std::vector<void*>& a, const std::vector<void*>& b)
{
    std::uint32_t bits = 0;
    for (std::uint32_t t = 0; t < tableCount && t < 32; ++t)
        if (sames[t] && !sames[t](a[t], b[t]))
            bits |= 1u << t;
    return bits;
}

void freeSlots(std::vector<void*>& saved)
{
    for (std::uint32_t t = 0; t < saved.size(); ++t)
        if (saved[t])
            frees[t](saved[t]);
    saved.clear();
}

void Frame::init(std::int32_t f)
{
    fun = f;
    tables.resize(tableCount, nullptr);
    prevTables.resize(tableCount, nullptr);
    for (std::uint32_t t = 0; t < tableCount; ++t)
    {
        tables[t] = makes[t](funSize[f]);
        prevTables[t] = makes[t](funSize[f]);
    }
    producer.assign(funSize[f], 0);
    stamp.reset(new std::atomic<std::uint64_t>[funSize[f]]);
    prevStamp.reset(new std::atomic<std::uint64_t>[funSize[f]]);
    for (std::uint32_t i = 0; i < funSize[f]; ++i)
    {
        stamp[i].store(0, std::memory_order_relaxed);
        prevStamp[i].store(0, std::memory_order_relaxed);
    }
}

void* slotTable(Frame* frame, std::uint32_t t, std::size_t local, bool write)
{
    if (prevGen == frame)
    {
        if (write)
        {
            std::fprintf(stderr, "AE_OVL: write to a previous generation (node local %zu)\n", local);
            std::abort();
        }
        return frame->prevTables[t];
    }
    // A node's slots are written by its own task only, and every reader is ordered after it (the schedule); a read
    // of a stale slot changes nothing.
    const std::uint64_t run = frame->id;
    const std::uint64_t at = frame->stamp[local].load(std::memory_order_acquire);
    if (at == run)
        return frame->tables[t];
    if (!write)
        return nullptr;
    for (std::uint32_t u = 0; u < tableCount; ++u)
        shifts[u](frame->tables[u], frame->prevTables[u], local);
    frame->prevStamp[local].store(at, std::memory_order_relaxed);
    frame->stamp[local].store(run, std::memory_order_release);
    return frame->tables[t];
}

void* table(Frame* frame, std::uint32_t t, void* (*)(std::size_t), void (*)(void*), void (*)(void*, std::size_t))
{
    return frame->tables[t];
}

/// The frame owning a call node's records (its function's frame on the chain),
/// or nullptr when the call belongs to a function in the shared slots.
static Frame* ownerOf(NodeID call, bool& shared)
{
    const std::int32_t f = call < funOf.size() ? funOf[call] : -1;
    shared = f < 0;
    if (shared)
        return nullptr;
    for (Frame* frame = top; frame; frame = frame->parent)
        if (frame->fun == f)
            return frame;
    return nullptr;
}

/// The frame a return site of `call` reads for callee unit f: the callee frame kept under the call's owner, valid
/// only if it ran (or a memo hit carried it) in the owner's current activation; under a frame-less owner, the frame
/// of the callee's call string (the caller's string at the return site plus the call).
static Frame* recordFor(NodeID call, std::int32_t f)
{
    bool shared = false;
    Frame* owner = ownerOf(call, shared);
    if (shared)
    {
        // The caller's call string, as callContext() gives it at the return site.
        const std::vector<const CallICFGNode*>* caller = tlsContext ? tlsContext : baseContext;
        if (!caller)
            return nullptr;
        std::vector<NodeID> key = contextIds(*caller);
        key.push_back(call);
        std::lock_guard<std::mutex> guard(sharedRecordsMutex);
        const auto found = sharedRecords.find({key, f});
        return found == sharedRecords.end() ? nullptr : found->second.get();
    }
    if (!owner)
        return nullptr;
    std::lock_guard<std::mutex> guard(owner->mutex);
    const auto found = owner->records.find({call, f});
    if (found == owner->records.end() || found->second->ownerRun != owner->id)
        return nullptr;
    return found->second.get();
}

Frame* resolve(std::size_t node)
{
    if (node >= funOf.size())
        return nullptr;
    const std::int32_t f = funOf[node];
    if (f < 0)
        return nullptr;
    if (forced && forced->fun == f)
        return forced;
    for (Frame* frame = top; frame; frame = frame->parent)
        if (frame->fun == f)
            return frame;
    if (via)
    {
        if (Frame* record = recordFor(via - 1, f))
        {
            viaReads.fetch_add(1, std::memory_order_relaxed);
            return record;
        }
        // A return site whose call has not run this callee in this caller
        // activation: no record means no state (the shared slots of overlay
        // functions stay empty while overlays are on).
        viaAbsent.fetch_add(1, std::memory_order_relaxed);
        return nullptr;
    }
    fallbacks.fetch_add(1, std::memory_order_relaxed);
    if (strict)
    {
        std::fprintf(stderr, "AE_OVL_STRICT: node %zu of overlay function %d read outside its activation (via=%u)\n",
                     node, f, via ? via - 1 : 0u);
        if (describe)
        {
            describe(node);
            if (via)
                describe(via - 1);
        }
        std::abort();
    }
    return nullptr;
}

struct Force
{
    Frame* saved;
    explicit Force(Frame* frame) : saved(forced) { forced = frame; }
    ~Force() { forced = saved; }
};

/// Reads of frame's nodes see its previous generation (a memo hit's values written outside the component).
struct PrevGen
{
    Frame* saved;
    explicit PrevGen(Frame* frame) : saved(prevGen) { prevGen = frame; }
    ~PrevGen() { prevGen = saved; }
};

/// The frame for an activation of callee unit f from `call` with call string `context`: the frame kept for that call
/// string, or a new one. A caller with a frame keeps it among its records under (call, f); a frame-less caller
/// under the full call string. Returns nullptr if the call's function has an overlay but no frame on the chain.
static Frame* acquire(NodeID call, std::int32_t f, const std::vector<const CallICFGNode*>& context, bool& created)
{
    bool shared = false;
    Frame* owner = ownerOf(call, shared);
    created = false;
    const auto make = [&]()
    {
        auto frame = std::make_unique<Frame>();
        frame->init(f);
        frame->context = context;
        created = true;
        return frame;
    };
    if (shared)
    {
        std::lock_guard<std::mutex> guard(sharedRecordsMutex);
        std::unique_ptr<Frame>& slot = sharedRecords[{contextIds(context), f}];
        if (!slot)
            slot = make();
        return slot.get();
    }
    if (!owner)
        return nullptr;
    std::lock_guard<std::mutex> guard(owner->mutex);
    std::unique_ptr<Frame>& slot = owner->records[{call, f}];
    // The owner's own frame is one per call string, so its record for (call, f) has this call string.
    if (slot && slot->context != context)
    {
        std::fprintf(stderr, "AE_OVL: frame for call %u reached with another call string\n", call);
        std::abort();
    }
    if (!slot)
        slot = make();
    slot->ownerRun = owner->id;
    return slot.get();
}

std::uint64_t producerAt(const Frame* frame, std::size_t node)
{
    return frame->producer.empty() ? 0 : frame->producer[localOf[node]];
}

std::uint64_t& producerOf(Frame* frame, std::size_t node)
{
    return frame->producer[localOf[node]];
}

std::uint64_t stampAt(const Frame* frame, std::size_t node)
{
    return frame->stamp[localOf[node]].load(std::memory_order_acquire);
}

std::uint64_t prevStampAt(const Frame* frame, std::size_t node)
{
    return frame->prevStamp[localOf[node]].load(std::memory_order_acquire);
}

/// A memo hit at head is possible when the frame's previous activation holds the head's result (it ran there, or a
/// hit carried it): memoRun is the run that computed it. Caller holds frame->mutex.
bool headValidLocked(const Frame* frame, NodeID head, std::uint64_t& memoRun)
{
    if (!frame->prevRun)
        return false;
    const auto found = frame->headRun.find(head);
    if (found == frame->headRun.end() || found->second.second != frame->prevRun)
        return false;
    memoRun = found->second.first;
    return true;
}
} // namespace ovl
} // namespace SVF

bool AbstractInterpretation::detStrict()
{
    static const bool on = []
    {
        const bool set = std::getenv("AE_DET_STRICT") && std::string(std::getenv("AE_DET_STRICT")) == "1";
        if (set)
            std::fprintf(stderr, "AE_DET_STRICT on\n");
        return set;
    }();
    return on;
}

bool AbstractInterpretation::ovlOn()
{
    return ovl::on;
}

bool AbstractInterpretation::ovlHead(const ICFGNode* node)
{
    return ovl::on && node->getId() < ovl::funOf.size() && ovl::funOf[node->getId()] >= 0;
}

AbstractInterpretation::OvlAt::OvlAt(const ICFGNode* node) : saved(ovl::via)
{
    const auto* ret = node ? SVFUtil::dyn_cast<RetICFGNode>(node) : nullptr;
    ovl::via = ret ? ret->getCallICFGNode()->getId() + 1 : 0;
}

AbstractInterpretation::OvlAt::~OvlAt()
{
    ovl::via = saved;
}

void AbstractInterpretation::ovlEnableTables()
{
    abstractTrace_.enableOverlay();
    definedValues_.enableOverlay();
    componentMemo_.lastContexts.enableOverlay();
}

namespace
{
namespace exact
{
struct Entry
{
    AbstractInterpretation::ExactProbe probe; // key and entry input of the stored run
    std::vector<void*> exit;                  // copies of the exit's tables (owned)
    std::vector<NodeID> context;              // the stored run's call string (AE_MEMO_INPUT_KEY: counts only)
    Entry(AbstractInterpretation::ExactProbe&& stored, std::vector<void*>&& slots)
        : probe(std::move(stored)), exit(std::move(slots)) {}
    Entry(const Entry&) = delete;
    Entry& operator=(const Entry&) = delete;
    ~Entry()
    {
        ovl::freeSlots(exit);
    }
};
std::mutex mutex;
std::map<std::vector<NodeID>, std::shared_ptr<Entry>> memo;
/// D-086 (owner, Boss #7598), AE_MEMO_INPUT_KEY=1: the key drops the call string. It is the callee unit, plus the
/// activation's depth when k is finite (calls below depth k are capped, so the same input at two depths can give
/// two exits: 21 e2fsck runs in PS #7578). Every stored input of a key is kept; a probe hits any identical one.
std::map<std::vector<NodeID>, std::vector<std::shared_ptr<Entry>>> inputMemo;
std::atomic<std::uint64_t> hits{0}, misses{0}, stored{0}, unreachable{0}, exitSlots{0}, noExit{0};
std::atomic<std::uint64_t> crossHits{0}; // AE_MEMO_INPUT_KEY: hits whose stored run had another call string
std::atomic<std::uint64_t> checked{0}, checkDiffs{0}; // AE_EXACT_MEMO_CHECK: hits re-run and compared
std::atomic<std::uint64_t> checkDiffTable[8];           // per table (0 trace, 1 defined, 2 memo-contexts, 3 support)
std::atomic<std::uint64_t> checkContextOnly{0}; // input key: only the exit's memo-contexts slot (the call string) differs
// Input key, print-only (Boss #7621): a miss whose input another activation stored while this one ran (the two ran
// concurrently, so neither hit). dupStoresSameContext: the other run had the same call string.
std::atomic<std::uint64_t> dupStores{0}, dupStoresSameContext{0};
/// AE_MEMO_INFLIGHT=1 with AE_MEMO_INPUT_KEY (Boss #7644), at 2+ threads: a miss registers its input as running; a
/// concurrent activation with an identical input waits for that run's store and then hits, instead of running the
/// body again. An activation never waits for a run on its own call string's prefix (an ancestor: the same input
/// recursing into itself), nor for a recursive callee. While it waits its thread runs ready tasks of its own DAG
/// (pre::waitFor).
struct InFlight
{
    const AbstractInterpretation::ExactProbe* probe; // the owner's probe; read only while listed (under mutex)
    std::vector<NodeID> context;                     // the owner's call string, its own call included
    std::uint64_t act = 0;                           // the owner's activation id (0: activations not tracked)
    std::atomic<bool> done{false};
};
std::map<std::vector<NodeID>, std::vector<std::shared_ptr<InFlight>>> inflight; // under mutex
std::atomic<std::uint64_t> flRegistered{0}, flWaits{0}, flWaitHits{0}, flWaitNoEntry{0}, flHelped{0}, flIdleWaits{0},
    flSleeps{0}, flNestCapped{0}, flSkipAncestor{0}, flSkipRecursive{0}, flReleasedUnstored{0};
// Boss #7670: total seconds the waits slept (found nothing to run) and spent waiting, in nanoseconds.
std::atomic<std::uint64_t> flSleptNs{0}, flWaitedNs{0}, flSleptReadyNs{0};
bool inflightOn()
{
    static const bool on = []
    {
        const char* value = std::getenv("AE_MEMO_INFLIGHT");
        return value && std::string(value) != "0";
    }();
    return on;
}
/// Unlist a record (caller holds mutex). True when it was listed.
bool unlistLocked(const std::shared_ptr<InFlight>& record, const std::vector<NodeID>& key)
{
    const auto it = inflight.find(key);
    if (it == inflight.end())
        return false;
    auto& records = it->second;
    const auto at = std::find(records.begin(), records.end(), record);
    if (at == records.end())
        return false;
    records.erase(at);
    if (records.empty())
        inflight.erase(it);
    return true;
}
/// The release handle kept in ExactProbe::inflight: destroying it without a store unlists the record and wakes
/// its waiters (they find no entry and run the body themselves).
struct InFlightHold
{
    std::shared_ptr<InFlight> record;
    std::vector<NodeID> key;
    ~InFlightHold();
};
InFlightHold::~InFlightHold()
{
    if (!record)
        return; // released by exactMemoStore
    bool listed;
    {
        std::lock_guard<std::mutex> guard(mutex);
        listed = unlistLocked(record, key);
    }
    if (listed)
        ++flReleasedUnstored;
    record->done.store(true, std::memory_order_release);
    pre::wake();
}
bool checkMode()
{
    static const bool on = std::getenv("AE_EXACT_MEMO_CHECK") != nullptr;
    return on;
}
bool inputKey()
{
    static const bool on = []
    {
        const char* value = std::getenv("AE_MEMO_INPUT_KEY");
        return value && std::string(value) != "0";
    }();
    return on;
}
/// AE_MEMO_INPUT_KEY=nodepth leaves the depth out under a finite k. Unsound (tests/memokey/tiny/depth.c turns a
/// May into Safe with it); it exists only to show that the depth case bites.
bool inputKeyNoDepth()
{
    static const bool on = []
    {
        const char* value = std::getenv("AE_MEMO_INPUT_KEY");
        return value && std::string(value) == "nodepth";
    }();
    return on;
}
} // namespace exact
} // namespace

std::atomic<std::uint64_t>& exactVisits()
{
    static std::atomic<std::uint64_t> visits{0}; // node transfers of the analysis (handleICFGNode)
    return visits;
}

bool AbstractInterpretation::exactMemoOn()
{
    static const bool enabled = []
    {
        const char* value = std::getenv("AE_EXACT_MEMO");
        return !value || std::string(value) != "0";
    }();
    // Reviewer #7329: only under D-076 (no callee subtree reaches a shared-slot recursive function) and
    // AE_OVL_STRICT (the paper configuration's checks).
    return enabled && ovl::on && ovl::strict && recTopOn();
}

bool AbstractInterpretation::exactMemoTry(const ICFGNode* entry, void* framePtr, std::optional<ExactProbe>& probe)
{
    auto* frame = static_cast<ovl::Frame*>(framePtr);
    const FunObjVar* fun = entry->getFun();
    // A callee whose WTO has no exit node (it never returns) has nothing to put back: not memoized.
    if (ovl::exitLocal[frame->fun] == UINT32_MAX)
    {
        ++exact::noExit;
        return false;
    }
    // The entry's merged input, probed as the component memo probes a head (merge, read, restore), inside the entry
    // component's own key and access scopes when the phase runs.
    std::optional<ComponentInput> input;
    std::vector<std::pair<SVF::Interval, SVF::AddressSet>> formals;
    const auto probeFormals = [&]
    {
        // What updateStateOnCall would join into each formal, without writing it.
        if (capOn() && capTopEntry(entry))
            return;
        for (const SVFStmt* statement : entry->getSVFStmts())
            if (const auto* callPE = SVFUtil::dyn_cast<CallPE>(statement))
            {
                SVF::Interval interval = SVF::Interval::bottom();
                SVF::AddressSet addresses = SVF::AddressSet::bottom();
                for (u32_t i = 0; i < callPE->getOpVarNum(); ++i)
                {
                    const ICFGNode* site = callPE->getOpCallICFGNode(i);
                    if (entryJoins(entry, site) && hasAbsState(site))
                    {
                        interval.joinWith(getInterval(callPE->getOpVar(i), site));
                        addresses.joinWith(getAddressSet(callPE->getOpVar(i), site));
                    }
                }
                formals.emplace_back(std::move(interval), std::move(addresses));
            }
    };
    {
        readcheck::Mute mute;
        if (pre::inPhase())
        {
            const PreList& list = preList(fun);
            std::uint32_t index = 0;
            while (index < list.comps.size())
            {
                const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(list.comps[index]);
                if (single && single->getICFGNode() == entry)
                    break;
                ++index;
            }
            if (index == list.comps.size())
                return false;
            KeyScope keys(list.keyReads[index], list.keyAdds[index]);
            AccessScope access(list, index);
            input = probeComponentInput(entry, true);
            if (input)
                probeFormals();
        }
        else
        {
            input = probeComponentInput(entry, true);
            if (input)
                probeFormals();
        }
    }
    if (!input)
    {
        ++exact::unreachable;
        return false;
    }
    input->layoutGeneration = summaryGeneration();
    // Reviewer #7329: the overflow detector's GEP offset table changes detection (as in the component memo's key).
    for (const auto& detector : detectors)
        if (const auto* overflow = SVFUtil::dyn_cast<BufOverflowDetector>(detector.get()))
            input->gepOffsetRevision = overflow->gepOffsetRevision();
    const auto same = [&](const exact::Entry& entry)
    {
        return entry.probe.formals == formals && ComponentInputEqual()(entry.probe.input, *input);
    };
    std::vector<NodeID> key;
    std::shared_ptr<exact::Entry> found;
    if (exact::inputKey())
    {
        // D-086: the callee unit and, with a finite k, the depth (handleFunction has pushed this activation's call,
        // so callContext().size() is the depth capCall compares with k).
        key.push_back(static_cast<NodeID>(frame->fun));
        if (capOn() && !exact::inputKeyNoDepth())
            key.push_back(static_cast<NodeID>(callContext().size()));
        // AE_MEMO_INFLIGHT (Boss #7644): only where activations run concurrently; not in check mode (every hit re-runs).
        const bool flActive = exact::inflightOn() && pre::inPhase() && pre::threads() > 1 && !exact::checkMode();
        const bool recursive = flActive && isRecursiveFun(fun);
        if (recursive)
            ++exact::flSkipRecursive;
        const auto scanStored = [&]
        {
            const auto it = exact::inputMemo.find(key);
            if (it != exact::inputMemo.end())
                for (const auto& entry : it->second)
                    if (same(*entry))
                        return entry;
            return std::shared_ptr<exact::Entry>();
        };
        std::shared_ptr<exact::InFlight> waitOn;
        if (!flActive || recursive)
        {
            pre::profLock(exact::mutex, 1);
            std::lock_guard<std::mutex> guard(exact::mutex, std::adopt_lock);
            found = scanStored();
        }
        else
        {
            std::vector<NodeID> context = ovl::contextIds(callContext());
            // The probe is built before the scan so that the scan and this run's registration are one step.
            probe = ExactProbe{key, std::move(*input), std::move(formals)};
            pre::profLock(exact::mutex, 1);
            std::lock_guard<std::mutex> guard(exact::mutex, std::adopt_lock);
            const auto it = exact::inputMemo.find(key);
            if (it != exact::inputMemo.end())
                for (const auto& entry : it->second)
                    if (entry->probe.formals == probe->formals && ComponentInputEqual()(entry->probe.input, probe->input))
                    {
                        found = entry;
                        break;
                    }
            if (!found)
            {
                std::shared_ptr<exact::InFlight> running;
                const auto fl = exact::inflight.find(key);
                if (fl != exact::inflight.end())
                    for (const auto& record : fl->second)
                        if (record->probe->formals == probe->formals &&
                                ComponentInputEqual()(record->probe->input, probe->input))
                        {
                            running = record;
                            break;
                        }
                // The run is an ancestor of this one when its activation is on this activation's stack (the probe
                // runs after this activation's id is pushed). The call-string prefix test it replaces also took a
                // sibling target of the same indirect call for an ancestor (tiny/ind_sib.c, barcode b8).
                const bool ancestor = running &&
                                      (running->act && !act::stack.empty()
                                       ? std::find(act::stack.begin(), act::stack.end(), running->act) != act::stack.end()
                                       : running->context.size() < context.size() &&
                                       std::equal(running->context.begin(), running->context.end(), context.begin()));
                if (ancestor)
                    ++exact::flSkipAncestor; // waiting would wait for itself
                else if (running)
                    waitOn = running;
                else
                {
                    auto record = std::make_shared<exact::InFlight>();
                    record->probe = &*probe;
                    record->context = std::move(context);
                    record->act = act::stack.empty() ? 0 : act::stack.back();
                    exact::inflight[key].push_back(record);
                    auto hold = std::make_shared<exact::InFlightHold>();
                    hold->record = std::move(record);
                    hold->key = key;
                    probe->inflight = std::move(hold);
                    ++exact::flRegistered;
                }
            }
        }
        if (waitOn)
        {
            ++exact::flWaits;
            const pre::WaitResult waited = pre::waitFor([&] { return waitOn->done.load(std::memory_order_acquire); });
            exact::flHelped += waited.helped;
            exact::flSleeps += waited.sleeps;
            exact::flSleptNs += static_cast<std::uint64_t>(waited.slept * 1e9);
            exact::flSleptReadyNs += static_cast<std::uint64_t>(waited.sleptReady * 1e9);
            exact::flWaitedNs += static_cast<std::uint64_t>(waited.waited * 1e9);
            exact::flIdleWaits += waited.sleeps > 0;
            exact::flNestCapped += waited.nestCapped;
            pre::profLock(exact::mutex, 1);
            std::lock_guard<std::mutex> guard(exact::mutex, std::adopt_lock);
            const auto it = exact::inputMemo.find(key);
            if (it != exact::inputMemo.end())
                for (const auto& entry : it->second)
                    if (entry->probe.formals == probe->formals && ComponentInputEqual()(entry->probe.input, probe->input))
                    {
                        found = entry;
                        break;
                    }
            ++(found ? exact::flWaitHits : exact::flWaitNoEntry);
        }
        if (probe)
        {
            // In-flight path: the probe already holds the input.
            if (found)
            {
                probe.reset(); // a hit stores nothing (flActive excludes check mode)
                const std::uint32_t exitLocal = ovl::exitLocal[frame->fun];
                ovl::restoreSlots(frame, exitLocal, found->exit);
                if (!act::stack.empty())
                    frame->producer[exitLocal] = act::stack.back();
                ++exact::hits;
                if (found->context != ovl::contextIds(callContext()))
                    ++exact::crossHits;
                return true;
            }
            ++exact::misses;
            return false;
        }
    }
    else
    {
        key = ovl::contextIds(callContext());
        key.push_back(static_cast<NodeID>(frame->fun));
        pre::profLock(exact::mutex, 1);
        std::lock_guard<std::mutex> guard(exact::mutex, std::adopt_lock);
        const auto it = exact::memo.find(key);
        if (it != exact::memo.end() && same(*it->second))
            found = it->second;
    }
    if (found)
    {
        // Hit: the callee's run is a function of this input, its call string and the generation; put its exit back
        // as written by this activation (return sites read it through the call's record) and run nothing inside.
        // Under AE_MEMO_INPUT_KEY the call string is not needed (D-086): nothing in the body reads it except the
        // depth cap (in the key) and the memo-contexts table, which only non-overlay heads read (componentCovered);
        // a callee exit is an overlay node, so its memo-contexts slot keeps the stored run's call string unread.
        if (exact::checkMode())
        {
            // Check mode: run the body anyway and compare its exit with the stored one when it is stored.
            ++exact::checked;
            probe = ExactProbe{std::move(key), std::move(*input), std::move(formals), found};
            return false;
        }
        const std::uint32_t exitLocal = ovl::exitLocal[frame->fun];
        ovl::restoreSlots(frame, exitLocal, found->exit);
        if (!act::stack.empty())
            frame->producer[exitLocal] = act::stack.back();
        ++exact::hits;
        if (exact::inputKey() && found->context != ovl::contextIds(callContext()))
            ++exact::crossHits;
        return true;
    }
    ++exact::misses;
    probe = ExactProbe{std::move(key), std::move(*input), std::move(formals)};
    return false;
}

namespace
{
/// AE_EXACT_MEMO_CHECK_VARS=1 (print-only, D-086): for a check whose exit states (table 0) differ, print the
/// variables whose interval, address set or initialization differ, and whether lifetimes differ.
void exactCheckVars(const char* fun, const void* storedSlot, const void* rerunSlot)
{
    // The value is the number of checks to print (default 40).
    static const int cap = std::getenv("AE_EXACT_MEMO_CHECK_VARS") ? std::max(1, std::atoi(std::getenv("AE_EXACT_MEMO_CHECK_VARS"))) : 0;
    static std::atomic<int> printed{0};
    if (!cap || !storedSlot || !rerunSlot || printed++ >= (cap == 1 ? 40 : cap))
        return;
    using Slot = std::pair<const ICFGNode* const, AbstractInterpretation::State>;
    const auto& a = static_cast<const Slot*>(storedSlot)->second;
    const auto& b = static_cast<const Slot*>(rerunSlot)->second;
    std::vector<Variable> variables;
    for (const auto* state : {&a, &b})
    {
        for (const Variable variable : state->numerical().supportVariables())
            variables.push_back(variable);
        for (const Variable variable : state->addresses().nonDefaultVariables())
            variables.push_back(variable);
        for (const Variable variable : state->numericalInitialization().nonDefaultVariables())
            variables.push_back(variable);
        for (const Variable variable : state->addressInitialization().nonDefaultVariables())
            variables.push_back(variable);
    }
    std::sort(variables.begin(), variables.end());
    variables.erase(std::unique(variables.begin(), variables.end()), variables.end());
    std::string out;
    int shown = 0;
    for (const Variable variable : variables)
    {
        const std::string left = a.interval(variable).toString() + " " + a.addressSet(variable).toString() + " i" +
                                 std::to_string(static_cast<int>(a.numericalInitialization().value(variable))) +
                                 std::to_string(static_cast<int>(a.addressInitialization().value(variable)));
        const std::string right = b.interval(variable).toString() + " " + b.addressSet(variable).toString() + " i" +
                                  std::to_string(static_cast<int>(b.numericalInitialization().value(variable))) +
                                  std::to_string(static_cast<int>(b.addressInitialization().value(variable)));
        if (left != right && shown++ < 6)
            out += std::string(" ") + (variable.role() == Variable::Role::ObjectContent ? "o" : "v") +
                   std::to_string(variable.id()) + "{" + left + " | " + right + "}";
    }
    const bool lifetimes = a.lifetimes().toString() != b.lifetimes().toString();
    std::fprintf(stderr, "AE_EXACT_MEMO_CHECK_VARS fun=%s vars=%zu differing=%d lifetimes_differ=%d identical=%d%s\n",
                 fun, variables.size(), shown, lifetimes ? 1 : 0, a.isIdenticalTo(b) ? 1 : 0, out.c_str());
}
} // namespace

void AbstractInterpretation::exactMemoStore(const ICFGNode* entry, void* framePtr, ExactProbe&& probe)
{
    auto* frame = static_cast<ovl::Frame*>(framePtr);
    if (probe.inflight)
    {
        // AE_MEMO_INFLIGHT: this run is listed as running. Unlist it and publish its entry in one step (the record
        // points at the probe, which moves into the entry), then wake its waiters: they find the entry and hit.
        auto hold = std::static_pointer_cast<exact::InFlightHold>(std::move(probe.inflight));
        std::shared_ptr<exact::InFlight> record = std::move(hold->record); // disarms the hold's release
        std::vector<void*> slots = ovl::saveSlots(frame, ovl::exitLocal[frame->fun]);
        std::vector<NodeID> context = ovl::contextIds(callContext());
        {
            pre::profLock(exact::mutex, 1);
            std::lock_guard<std::mutex> guard(exact::mutex, std::adopt_lock);
            exact::unlistLocked(record, hold->key);
            auto stored = std::make_shared<exact::Entry>(std::move(probe), std::move(slots));
            stored->context = std::move(context);
            for (void* slot : stored->exit)
                exact::exitSlots += slot != nullptr;
            auto& entries = exact::inputMemo[stored->probe.key];
            for (const auto& entry : entries)
                if (entry->probe.formals == stored->probe.formals &&
                        ComponentInputEqual()(entry->probe.input, stored->probe.input))
                {
                    ++exact::dupStores;
                    exact::dupStoresSameContext += entry->context == stored->context;
                    break;
                }
            entries.push_back(std::move(stored));
            ++exact::stored;
        }
        record->done.store(true, std::memory_order_release);
        pre::wake();
        return;
    }
    auto stored = std::make_shared<exact::Entry>(std::move(probe), ovl::saveSlots(frame, ovl::exitLocal[frame->fun]));
    stored->context = ovl::contextIds(callContext());
    for (void* slot : stored->exit)
        exact::exitSlots += slot != nullptr;
    const bool rerun = stored->probe.checkAgainst != nullptr;
    if (rerun)
    {
        const auto* before = static_cast<const exact::Entry*>(stored->probe.checkAgainst.get());
        std::uint32_t bits = ovl::differingSlots(before->exit, stored->exit);
        // Input key: a stored run from another call string wrote that call string into the exit's memo-contexts
        // slot (table 2), which no overlay node reads; count it apart from real differences.
        if (exact::inputKey() && before->context != stored->context && (bits & 4u))
        {
            bits &= ~4u;
            ++exact::checkContextOnly;
        }
        if (bits & 1u)
            exactCheckVars(entry->getFun()->getName().c_str(), before->exit[0], stored->exit[0]);
        for (int table = 0; table < 8; ++table)
            if (bits >> table & 1u)
            {
                ++exact::checkDiffTable[table];
                if (exact::checkDiffs++ < 10)
                    std::fprintf(stderr, "AE_EXACT_MEMO_CHECK diff fun=%s table=%d depth=%zu stored=%s rerun=%s\n",
                                 entry->getFun()->getName().c_str(), table, stored->context.size(),
                                 before->exit[table] ? "set" : "empty", stored->exit[table] ? "set" : "empty");
            }
        stored->probe.checkAgainst.reset();
    }
    pre::profLock(exact::mutex, 1);
    std::lock_guard<std::mutex> guard(exact::mutex, std::adopt_lock);
    if (exact::inputKey())
    {
        // A check-mode rerun keeps the first stored run (its input is already there).
        if (!rerun)
        {
            auto& entries = exact::inputMemo[stored->probe.key];
            for (const auto& entry : entries)
                if (entry->probe.formals == stored->probe.formals &&
                        ComponentInputEqual()(entry->probe.input, stored->probe.input))
                {
                    ++exact::dupStores;
                    exact::dupStoresSameContext += entry->context == stored->context;
                    break;
                }
            entries.push_back(stored);
        }
    }
    else
        exact::memo.insert_or_assign(stored->probe.key, stored);
    ++exact::stored;
}

void AbstractInterpretation::ovlReport()
{
    if (ovl::on && !exactMemoOn())
        std::fprintf(stderr, "AE_EXACT_MEMO off strict=%d d076=%d\n", ovl::strict ? 1 : 0, recTopOn() ? 1 : 0);
    if (exactMemoOn())
    {
        std::fprintf(stderr, "AE_EXACT_MEMO hits=%llu misses=%llu stored=%llu unreachable=%llu entries=%zu "
                     "exit_slots=%llu node_visits=%llu checked=%llu check_diffs=%llu no_exit=%llu\n", (unsigned long long)exact::hits.load(),
                     (unsigned long long)exact::misses.load(), (unsigned long long)exact::stored.load(),
                     (unsigned long long)exact::unreachable.load(), exact::memo.size(),
                     (unsigned long long)exact::exitSlots.load(), (unsigned long long)exactVisits().load(),
                     (unsigned long long)exact::checked.load(), (unsigned long long)exact::checkDiffs.load(),
                     (unsigned long long)exact::noExit.load());
        if (exact::checkMode())
            std::fprintf(stderr, "AE_EXACT_MEMO_CHECK by_table trace=%llu defined=%llu memo_contexts=%llu support=%llu\n",
                         (unsigned long long)exact::checkDiffTable[0].load(), (unsigned long long)exact::checkDiffTable[1].load(),
                         (unsigned long long)exact::checkDiffTable[2].load(), (unsigned long long)exact::checkDiffTable[3].load());
        if (exact::inputKey())
        {
            std::size_t inputs = 0, widest = 0;
            for (const auto& [key, entries] : exact::inputMemo)
            {
                inputs += entries.size();
                widest = std::max(widest, entries.size());
            }
            std::fprintf(stderr, "AE_MEMO_INPUT_KEY depth_in_key=%d keys=%zu inputs=%zu widest=%zu cross_hits=%llu "
                         "check_context_only=%llu dup_stores=%llu dup_same_context=%llu\n",
                         capOn() && !exact::inputKeyNoDepth() ? 1 : 0, exact::inputMemo.size(), inputs, widest,
                         (unsigned long long)exact::crossHits.load(), (unsigned long long)exact::checkContextOnly.load(),
                         (unsigned long long)exact::dupStores.load(), (unsigned long long)exact::dupStoresSameContext.load());
            if (exact::inflightOn())
                std::fprintf(stderr, "AE_MEMO_INFLIGHT registered=%llu waits=%llu wait_hits=%llu wait_no_entry=%llu "
                             "helped_tasks=%llu idle_waits=%llu sleeps=%llu nest_capped=%llu skip_ancestor=%llu "
                             "skip_recursive=%llu released_unstored=%llu listed_at_end=%zu slept_s=%.4f waited_s=%.4f slept_others_ready_s=%.4f\n",
                             (unsigned long long)exact::flRegistered.load(), (unsigned long long)exact::flWaits.load(),
                             (unsigned long long)exact::flWaitHits.load(), (unsigned long long)exact::flWaitNoEntry.load(),
                             (unsigned long long)exact::flHelped.load(), (unsigned long long)exact::flIdleWaits.load(),
                             (unsigned long long)exact::flSleeps.load(), (unsigned long long)exact::flNestCapped.load(),
                             (unsigned long long)exact::flSkipAncestor.load(), (unsigned long long)exact::flSkipRecursive.load(),
                             (unsigned long long)exact::flReleasedUnstored.load(), exact::inflight.size(),
                             exact::flSleptNs.load() / 1e9, exact::flWaitedNs.load() / 1e9,
                             exact::flSleptReadyNs.load() / 1e9);
        }
    }
    if (!ovl::on)
        return;
    std::size_t sharedTables = 0;
    for (const auto& [key, record] : ovl::sharedRecords)
        sharedTables += record ? 1 : 0;
    std::fprintf(stderr, "AE_OVL_STATS frames=%llu peak_live=%llu live_end=%llu prev_taken=%llu records_stored=%llu "
                 "records_moved=%llu hits=%llu hits_c_context=%llu input_run_mismatch=%llu via_reads=%llu via_absent=%llu fallbacks=%llu shared_records=%zu memo_inputs=%zu memo_frames=%llu split_overlay=%llu touched_put=%llu trimmed_children=%llu\n",
                 (unsigned long long)ovl::made.load(), (unsigned long long)ovl::peak.load(),
                 (unsigned long long)ovl::live.load(), (unsigned long long)ovl::prevTaken.load(),
                 (unsigned long long)ovl::recordsStored.load(), (unsigned long long)ovl::recordsMoved.load(),
                 (unsigned long long)ovl::hitsFromPrev.load(), (unsigned long long)ovl::hitsCContext,
                 (unsigned long long)ovl::inputRunMismatch.load(),
                 (unsigned long long)ovl::viaReads.load(),
                 (unsigned long long)ovl::viaAbsent.load(),
                 (unsigned long long)ovl::fallbacks.load(), sharedTables, componentMemo_.inputs.size(),
                 (unsigned long long)ovl::memoStored.load(), (unsigned long long)ovl::splitOverlay.load(),
                 (unsigned long long)ovl::touchedPut.load(), (unsigned long long)ovl::trimmedChildren.load());
    // Post-analysis reads (digest, reports) see the shared slots only.
    ovl::sharedRecords.clear();
    ovl::on = false;
    ovlRan_ = true;
}

AbstractInterpretation::ActTask AbstractInterpretation::actTaskCapture()
{
    return ActTask{ovl::top, act::stack, ovl::via, ovl::forced};
}

AbstractInterpretation::ActTaskScope::ActTaskScope(const ActTask& task)
{
    // Activation ids are unique, so the same top frame and the same innermost
    // activation at the same depth mean the same stack.
    if (ovl::top == task.top && ovl::via == task.via && ovl::forced == task.forced &&
            act::stack.size() == task.stack.size() &&
            (task.stack.empty() || act::stack.back() == task.stack.back()))
        return;
    installed = true;
    saved = ActTask{ovl::top, std::move(act::stack), ovl::via, ovl::forced};
    ovl::top = static_cast<ovl::Frame*>(task.top);
    act::stack = task.stack;
    ovl::via = task.via;
    ovl::forced = static_cast<ovl::Frame*>(task.forced);
}

AbstractInterpretation::ActTaskScope::~ActTaskScope()
{
    if (!installed)
        return;
    ovl::top = static_cast<ovl::Frame*>(saved.top);
    act::stack = std::move(saved.stack);
    ovl::via = saved.via;
    ovl::forced = static_cast<ovl::Frame*>(saved.forced);
}

namespace
{
namespace wpo
{
/// AE_WPO_A (c′): the bits each loop head stored for its carried edges, per activation frame (null: no overlay).
/// Sharded; a head writes its own edges' bits before its body runs, the body's first nodes read them.
struct Shard
{
    std::mutex mutex;
    std::map<std::pair<const void*, const IntraCFGEdge*>, char> bits;
};
std::array<Shard, 64> shards;
Shard& shardOf(const void* frame, const IntraCFGEdge* edge)
{
    const std::size_t h = std::hash<const void*>()(frame) * 31 + std::hash<const void*>()(edge);
    return shards[h % shards.size()];
}
std::atomic<std::uint64_t> steps{0}, stored{0}, lookups{0}, missing{0};
} // namespace wpo
} // namespace
namespace SVF
{
std::atomic<std::uint64_t> wpoBitsKeptGoing{0}; // AE_WPO_A: passes run only because a carried bit changed
}
namespace
{
namespace wpo
{
struct Stats
{
    ~Stats()
    {
        const char* on = std::getenv("AE_WPO_A");
        if (on && std::string(on) != "0")
            std::fprintf(stderr, "AE_WPO_A head_steps=%llu bits_stored=%llu lookups=%llu missing=%llu "
                         "bits_kept_going=%llu\n",
                         (unsigned long long)steps.load(), (unsigned long long)stored.load(),
                         (unsigned long long)lookups.load(), (unsigned long long)missing.load(),
                         (unsigned long long)SVF::wpoBitsKeptGoing.load());
    }
} stats;
} // namespace wpo
} // namespace

bool AbstractInterpretation::wpoA()
{
    static const bool on = []
    {
        const char* value = std::getenv("AE_WPO_A");
        return value && std::string(value) != "0";
    }();
    return on;
}

const void* AbstractInterpretation::wpoFrame(const ICFGNode* node) const
{
    return ovl::on ? ovl::resolve(node->getId()) : nullptr;
}

void AbstractInterpretation::wpoPrepare()
{
    wpoBackEdges_.clear();
    wpoCarried_.clear();
    if (!wpoA() || !depCtl_)
        return;
    std::uint64_t edges = 0, readers = 0, noCommon = 0;
    for (const auto& [fun, wto] : preAnalysis->getFuncToWTO())
    {
        (void)fun;
        std::unordered_map<const ICFGNode*, std::uint32_t> pos;
        std::unordered_map<const ICFGNode*, std::vector<const ICFGCycleWTO*>> chain;
        std::vector<const ICFGNode*> linear;
        std::vector<const ICFGCycleWTO*> stack;
        std::function<void(const ICFGWTOComp*)> walk = [&](const ICFGWTOComp* comp)
        {
            if (const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp))
            {
                const ICFGNode* node = single->getICFGNode();
                pos.emplace(node, static_cast<std::uint32_t>(linear.size()));
                linear.push_back(node);
                chain[node] = stack;
                return;
            }
            const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(comp);
            stack.push_back(cycle);
            const ICFGNode* head = cycle->head()->getICFGNode();
            pos.emplace(head, static_cast<std::uint32_t>(linear.size()));
            linear.push_back(head);
            chain[head] = stack;
            for (const ICFGWTOComp* child : cycle->getWTOComponents())
                walk(child);
            stack.pop_back();
        };
        for (const ICFGWTOComp* comp : wto->getWTOComponents())
            walk(comp);
        for (const ICFGNode* v : linear)
        {
            if (!depControlled(v) || depCtl_->entryOf(v))
                continue;
            const DepControl::Parents* parents = depCtl_->parents(v);
            if (!parents)
                continue;
            const auto& vLoops = chain[v];
            bool any = false;
            for (const IntraCFGEdge* edge : parents->edges)
            {
                const ICFGNode* branch = edge->getSrcNode();
                const auto pb = pos.find(branch);
                if (pb == pos.end() || pb->second <= pos.at(v))
                    continue;
                const auto& bLoops = chain[branch];
                const ICFGCycleWTO* common = nullptr;
                for (std::size_t i = 0; i < vLoops.size() && i < bLoops.size() && vLoops[i] == bLoops[i]; ++i)
                    common = vLoops[i];
                if (!common)
                {
                    ++noCommon;
                    continue;
                }
                const ICFGNode* head = common->head()->getICFGNode();
                if (head == v)
                    continue; // into the head: W5 allows it
                wpoBackEdges_[v].emplace_back(edge, head);
                wpoCarried_[head].push_back(edge);
                ++edges;
                any = true;
            }
            readers += any;
        }
    }
    SVFUtil::errs() << "AE_WPO_A carried_edges=" << edges << " readers=" << readers << " heads="
                    << wpoCarried_.size() << " no_common_loop=" << noCommon << '\n';
}

bool AbstractInterpretation::wpoBit(const IntraCFGEdge* edge, const ICFGNode* head)
{
    ++wpo::lookups;
    const void* frame = wpoFrame(head);
    {
        wpo::Shard& shard = wpo::shardOf(frame, edge);
        std::lock_guard<std::mutex> guard(shard.mutex);
        const auto found = shard.bits.find({frame, edge});
        if (found != shard.bits.end())
            return found->second != 0;
    }
    ++wpo::missing;
    return depEdgeLive(edge);
}

std::vector<char> AbstractInterpretation::wpoHeadStep(const ICFGNode* head)
{
    std::vector<char> bits;
    const auto carried = wpoCarried_.find(head);
    if (carried == wpoCarried_.end())
        return bits;
    ++wpo::steps;
    const void* frame = wpoFrame(head);
    bits.reserve(carried->second.size());
    for (const IntraCFGEdge* edge : carried->second)
        bits.push_back(depEdgeLive(edge) ? 1 : 0);
    for (std::size_t i = 0; i < bits.size(); ++i)
    {
        const IntraCFGEdge* edge = carried->second[i];
        wpo::Shard& shard = wpo::shardOf(frame, edge);
        std::lock_guard<std::mutex> guard(shard.mutex);
        shard.bits[{frame, edge}] = bits[i];
    }
    wpo::stored += bits.size();
    return bits;
}

void AbstractInterpretation::wpoHeadDone(const ICFGNode* head)
{
    const auto carried = wpoCarried_.find(head);
    if (carried == wpoCarried_.end())
        return;
    const void* frame = wpoFrame(head);
    for (const IntraCFGEdge* edge : carried->second)
    {
        wpo::Shard& shard = wpo::shardOf(frame, edge);
        std::lock_guard<std::mutex> guard(shard.mutex);
        shard.bits.erase({frame, edge});
    }
}

void AbstractInterpretation::ovlShadowRan(const ICFGNode* head)
{
    // Diagnostic bookkeeping, one thread only: behind AE_OVL_SHADOW under C so
    // timed one-thread runs carry no cost the parallel runs lack (Boss #4174).
    static const bool shadow = !cSameRules() || std::getenv("AE_OVL_SHADOW") != nullptr;
    if (shadow && ovl::on && ovl::strict && pre::threads() <= 1 && ovl::resolve(head->getId()))
        ovl::shadowLast[head->getId()] = callContext();
}

const AbstractInterpretation::ComponentInput* AbstractInterpretation::ovlMemoPrev(const ICFGNode* head) const
{
    // Item 6: the frame's own memo, if its previous activation holds the head's result (exact call string).
    ovl::Frame* frame = ovl::resolve(head->getId());
    if (!frame)
        return nullptr;
    // Only this head's task touches the entry; the lock covers the map.
    std::lock_guard<std::mutex> guard(frame->mutex);
    std::uint64_t memoRun = 0;
    if (!ovl::headValidLocked(frame, head->getId(), memoRun))
        return nullptr;
    const auto found = frame->memo.find(head->getId());
    if (found == frame->memo.end() || static_cast<OvlMemo*>(found->second.get())->run != memoRun)
        return nullptr;
    return &static_cast<OvlMemo*>(found->second.get())->input;
}

void AbstractInterpretation::ovlMemoStore(const ICFGNode* head, ComponentInput&& input)
{
    ovl::Frame* frame = ovl::resolve(head->getId());
    if (!frame)
    {
        std::fprintf(stderr, "AE_OVL: memo input at head %u outside its activation\n", head->getId());
        std::abort();
    }
    auto memo = std::make_shared<OvlMemo>(OvlMemo{std::move(input), act::stack.empty() ? 0 : act::stack.back()});
    std::lock_guard<std::mutex> guard(frame->mutex);
    frame->memo[head->getId()] = std::move(memo);
    ++ovl::memoStored;
}

bool AbstractInterpretation::ovlCallee(const FunObjVar* fun) const
{
    const NodeID entry = icfg->getFunEntryICFGNode(fun)->getId();
    return ovl::on && entry < ovl::funOf.size() && ovl::funOf[entry] >= 0;
}

bool AbstractInterpretation::ovlHitPossible(const ICFGNode* head) const
{
    ovl::Frame* frame = ovl::resolve(head->getId());
    if (!frame)
        return false;
    std::lock_guard<std::mutex> guard(frame->mutex);
    std::uint64_t memoRun = 0;
    return ovl::headValidLocked(frame, head->getId(), memoRun);
}

/// Whether the previous activation's frame holds a table at node.
static bool ovlPrevHas(const AbstractInterpretation& engine, ovl::Frame* prev, const ICFGNode* node,
                       const std::function<bool(const ICFGNode*)>& has)
{
    (void)engine;
    ovl::Force force(prev);
    return has(node);
}

void AbstractInterpretation::ovlPrepare(const std::vector<const FunObjVar*>& roots)
{
    if (!std::getenv("AE_OVL") || !entryCallerOnly())
        return;
    // Readers after the fixpoint see only shared slots (review #2095 P1): the
    // relational arms (Post, DUET/Impact packing, integrated or demand-driven
    // passes) read every node's state, so overlays refuse to run with them.
    if (RelationalOptions::Enabled() || RelationalOptions::PostCheck() || RelationalOptions::Integrated() ||
            !RelationalOptions::Demand().empty())
    {
        std::fprintf(stderr, "AE_OVL: refused, a relational arm reads node states after the analysis\n");
        std::exit(2);
    }
    const std::size_t nodes = icfg->getTotalNodeNum() + 1;
    ovl::funOf.assign(nodes, -1);
    ovl::localOf.assign(nodes, 0);
    const std::set<const FunObjVar*> rootSet(roots.begin(), roots.end());
    for (const auto& [fun, wto] : preAnalysis->getFuncToWTO())
    {
        if (rootSet.count(fun) || isRecursiveFun(fun))
            continue;
        std::vector<const ICFGNode*> body;
        for (const ICFGWTOComp* comp : wto->getWTOComponents())
            collectNodes(comp, body);
        const auto index = static_cast<std::int32_t>(ovl::funSize.size());
        std::uint32_t local = 0, exit = UINT32_MAX;
        ovlFunNodes_.emplace_back();
        for (const ICFGNode* node : body)
        {
            if (node->getId() >= nodes || ovl::funOf[node->getId()] >= 0)
                continue;
            ovl::funOf[node->getId()] = index;
            ovlFunNodes_.back().push_back(node);
            if (SVFUtil::isa<FunExitICFGNode>(node))
                exit = local;
            ovl::localOf[node->getId()] = local++;
        }
        ovl::funSize.push_back(local);
        ovl::exitLocal.push_back(exit);
    }
    ovlEnableTables();
    static ICFG* describedIcfg = icfg;
    describedIcfg = icfg;
    ovl::describe = [](std::size_t id)
    {
        const ICFGNode* node = describedIcfg->getICFGNode(static_cast<NodeID>(id));
        std::fprintf(stderr, "  node %zu: %s\n", id, node->toString().substr(0, 160).c_str());
    };
    ovl::strict = std::getenv("AE_OVL_STRICT") != nullptr;
    ovl::baseContext = &activeCallContext_;
    ovlDigestOn_ = std::getenv("AE_PRE_DIGEST") != nullptr;
    if (ovlDigestOn_)
        preDigestNames();
    ovl::on = true;
    std::fprintf(stderr, "AE_OVL functions=%zu strict=%d\n", ovl::funSize.size(), ovl::strict ? 1 : 0);
}

bool AbstractInterpretation::actEmptyOn()
{
    if (!act::checked)
    {
        act::checked = true;
        act::on = std::getenv("AE_ACT_EMPTY") != nullptr;
        // Parallel C: under overlays (AE_OVL with AE_ENTRY_CALLER) the
        // pre-scheduled runtime runs C (step 3: one thread in DAG order;
        // step 4: thread-safe activation state).
        const char* entryCaller = std::getenv("AE_ENTRY_CALLER");
        const bool overlays = std::getenv("AE_OVL") && entryCaller && std::atoi(entryCaller) > 0;
        const char* threadText = std::getenv("AE_PRE_THREADS");
        const unsigned long threadCount = threadText ? std::strtoul(threadText, nullptr, 10) : 0;
        (void)threadCount;
        if (act::on && threadText && !overlays)
        {
            SVFUtil::errs() << "AE_ACT_EMPTY: sequential runs only (unset AE_PRE_THREADS; "
                               "the pre-scheduled runtime needs AE_OVL with AE_ENTRY_CALLER)\n";
            std::abort();
        }
    }
    return act::on;
}

void AbstractInterpretation::actTake(const ICFGNode* node, ActTables& out)
{
    const auto state = abstractTrace_.find(node);
    if (state != abstractTrace_.end())
    {
        out.state.emplace(std::move(state->second));
        abstractTrace_.erase(node);
    }
    const auto defined = definedValues_.find(node);
    if (defined != definedValues_.end())
    {
        out.defined.emplace(std::move(defined->second));
        definedValues_.erase(node);
    }
}

void AbstractInterpretation::actPut(const ICFGNode* node, ActTables& in)
{
    if (in.state)
        abstractTrace_.insert_or_assign(node, std::move(*in.state));
    if (in.defined)
        definedValues_.insert_or_assign(node, std::move(*in.defined));
}

AbstractInterpretation::ActScope::ActScope(AbstractInterpretation& engine, const FunObjVar* fun,
        const ICFGNode* entry, bool root, bool recursive)
    : active(actEmptyOn())
{
    if (!active)
        return;
    const std::uint64_t id = ++act::nextId;
    {
        std::lock_guard<std::mutex> guard(act::parentMutex);
        if (act::parentOf.size() <= id)
            act::parentOf.resize(id + 1, 0);
        act::parentOf[id] = act::stack.empty() ? 0 : act::stack.back();
    }
    act::stack.push_back(id);
    ++act::activations;
    if (recursive)
    {
        ++act::skippedRecursive;
        return;
    }
    if (ovl::on)
    {
        // Overlay functions get a fresh frame; the previous activation from
        // the same call site in the same caller activation serves put-back.
        const NodeID entryId = entry->getId();
        const std::int32_t f = entryId < ovl::funOf.size() ? ovl::funOf[entryId] : -1;
        const ComponentContext& context = engine.callContext();
        // -ae-context-depth: a post-pass root of an overlay function gets a frame with no caller.
        const bool capRoot = !context.empty() && !context.back() && engine.capRootFrame(fun);
        if (f < 0 || context.empty() || (!context.back() && !capRoot))
            return;
        caller = context.back();
        // Item 6: one frame per call string, reused in place (no prev, no put-back copies, no trimming).
        ovl::Frame* frame = nullptr;
        bool created = false;
        if (caller)
        {
            frame = ovl::acquire(caller->getId(), f, context, created);
            if (!frame)
            {
                std::fprintf(stderr, "AE_OVL: no frame owns call %u\n", caller->getId());
                std::abort();
            }
            ovl::recordsStored += created;
        }
        else
        {
            // -ae-context-depth post-pass root: no call site keeps it.
            frame = new ovl::Frame();
            frame->init(f);
            frame->context = context;
            ownsFrame = true;
        }
        if (frame->busy.exchange(true))
        {
            std::fprintf(stderr, "AE_OVL: frame of call string (depth %zu, fun %d) held by two live activations\n",
                         context.size(), f);
            std::abort();
        }
        ovl::prevTaken += frame->id != 0;
        frame->prevRun = frame->id;
        frame->id = id;
        frame->parent = ovl::top;
        ovl::top = frame;
        this->frame = frame;
        this->engine = &engine;
        return;
    }
    auto& nodes = engine.actNodes_[fun];
    if (nodes.empty())
    {
        const auto found = engine.preAnalysis->getFuncToWTO().find(fun);
        if (found != engine.preAnalysis->getFuncToWTO().end())
            for (const ICFGWTOComp* comp : found->second->getWTOComponents())
                collectNodes(comp, nodes);
    }
    // The root's entry holds the arguments set up before the call.
    for (const ICFGNode* node : nodes)
    {
        if (root && node == entry)
            continue;
        ActTables taken;
        engine.actTake(node, taken);
        if (!taken.state && !taken.defined && !taken.support)
            continue;
        taken.producer = node->getId() < act::handledBy.size() ? act::handledBy[node->getId()] : 0;
        engine.actRetired_.insert_or_assign(node, std::move(taken));
        ++act::retired;
    }
}

AbstractInterpretation::ActScope::~ActScope()
{
    if (!active)
        return;
    act::stack.pop_back();
    if (!frame)
        return;
    // Item 6: the frame stays where it is kept (its owner's records, or the shared records under its call string).
    auto* done = static_cast<ovl::Frame*>(frame);
    if (engine->ovlDigestOn_)
        engine->ovlDigestActivation(done);
    ovl::top = done->parent;
    // Memory fix: the activation's callee frames served reuse within it; keep their exits only (their own children
    // go with them), so frames live as long as their caller's activation, as before item 6.
    {
        std::lock_guard<std::mutex> guard(done->mutex);
        for (auto& [key, child] : done->records)
        {
            child->trimInPlace();
            ++ovl::trimmedChildren;
        }
    }
    done->busy.store(false);
    if (ownsFrame)
        delete done;
}

void AbstractInterpretation::actHandled(const ICFGNode* node)
{
    if (!act::on || act::stack.empty())
        return;
    if (ovl::on)
        if (ovl::Frame* frame = ovl::resolve(node->getId()))
        {
            ovl::producerOf(frame, node->getId()) = act::stack.back();
            return;
        }
    act::slot(act::handledBy, node->getId()) = act::stack.back();
}

void AbstractInterpretation::actRan(const ICFGNode* head)
{
    if (ovl::on && !act::stack.empty())
        if (ovl::Frame* frame = ovl::resolve(head->getId()))
        {
            {
                std::lock_guard<std::mutex> guard(frame->mutex);
                frame->headRun[head->getId()] = {act::stack.back(), frame->id};
            }
            act::emptyRuns += ovl::producerAt(frame, head->getId()) != act::stack.back();
            return;
        }
    if (act::on && !act::stack.empty())
    {
        act::slot(act::lastRun, head->getId()) = act::stack.back();
        const bool empty = head->getId() >= act::handledBy.size() ||
                           act::handledBy[head->getId()] != act::stack.back();
        act::slot(act::lastRunEmpty, head->getId()) = empty;
        act::emptyRuns += empty;
    }
}

// The memo check under empty overlays (Felix, memo-shadow-empty on 1349d4ff):
// the states a hit would put back, compared with a fresh recompute.
AbstractInterpretation::ActCheckSnapshot AbstractInterpretation::actCheckSnapshot(
    const ICFGWTOComp* comp) const
{
    std::vector<const ICFGNode*> nodes;
    collectNodes(comp, nodes);
    ActCheckSnapshot snapshot;
    // The defined values and support of the tables currently in force (the
    // live frame, or the memo run's under ovl::Force).
    const auto withTables = [&](const ICFGNode* node)
    {
        ActCheckState& entry = snapshot.at(node);
        const auto defined = std::as_const(definedValues_).find(node);
        if (defined != definedValues_.end())
            entry.defined = defined->second;
        entry.support = actCheckSupport(node);
    };
    if (ovl::Frame* frame = ovl::on ? ovl::resolve(nodes.front()->getId()) : nullptr)
    {
        ovl::Frame* prev = frame->prev.get();
        std::uint64_t prevRun = 0;
        if (prev)
        {
            std::lock_guard<std::mutex> guard(prev->mutex);
            const auto found = prev->headRun.find(nodes.front()->getId());
            prevRun = found == prev->headRun.end() ? 0 : found->second.first;
        }
        for (const auto* node : nodes)
        {
            const auto live = abstractTrace_.find(node);
            if (live != abstractTrace_.end())
            {
                snapshot.emplace(node, ActCheckState{live->second, "live"});
                withTables(node);
                continue;
            }
            if (!prev || !prevRun)
            {
                snapshot.emplace(node, ActCheckState{std::nullopt, "no-retired"});
                continue;
            }
            ovl::Force force(prev);
            const auto old = abstractTrace_.find(node);
            if (old == abstractTrace_.end())
                snapshot.emplace(node, ActCheckState{std::nullopt, "no-retired"});
            else if (ovl::producerAt(prev, node->getId()) != prevRun)
                snapshot.emplace(node, ActCheckState{std::nullopt, "wrong-producer"});
            else
            {
                snapshot.emplace(node, ActCheckState{old->second, "put-back"});
                withTables(node);
            }
        }
        return snapshot;
    }
    const auto memoRun = act::lastRunOf(nodes.front()->getId());
    for (const auto* node : nodes)
    {
        const auto live = abstractTrace_.find(node);
        if (live != abstractTrace_.end())
        {
            snapshot.emplace(node, ActCheckState{live->second, "live"});
            withTables(node);
        }
        else
        {
            const auto retired = actRetired_.find(node);
            if (retired == actRetired_.end())
                snapshot.emplace(node, ActCheckState{std::nullopt, "no-retired"});
            else if (retired->second.producer != memoRun)
                snapshot.emplace(node, ActCheckState{std::nullopt, "wrong-producer"});
            else
            {
                ActCheckState entry{retired->second.state, "put-back"};
                entry.defined = retired->second.defined;
                entry.support = retired->second.support;
                snapshot.emplace(node, std::move(entry));
            }
        }
    }
    return snapshot;
}

void AbstractInterpretation::memoCounterMiss(bool gep, bool layout)
{
    ++(gep && layout ? act::counterMissBoth : gep ? act::counterMissGep : act::counterMissLayout);
}

namespace
{
// AE_MEMO_HEAD_HITS: hits, misses and counter-only misses per head.
std::mutex headProbeMutex;
std::map<NodeID, std::array<std::uint64_t, 3>> headProbes;
}

void AbstractInterpretation::memoHeadProbe(NodeID head, bool hit, bool counterOnly)
{
    std::lock_guard<std::mutex> guard(headProbeMutex);
    auto& counts = headProbes[head];
    ++counts[hit ? 0 : 1];
    counts[2] += counterOnly;
}

std::pair<bool, bool> AbstractInterpretation::actCheckChanged(
    const ICFGNode* head, const ActCheckSnapshot& expected, std::map<std::string, std::size_t>& cells) const
{
    bool changed = false, grew = false;
    static const bool explain = std::getenv("AE_ACT_MEMO_EXPLAIN") != nullptr;
    static const bool alignCallPhase = std::getenv("AE_MEMO_CALL_PHASE") != nullptr;
    static std::set<std::pair<NodeID, NodeID>> explained;
    for (const auto& [node, snapshot] : expected)
    {
        const auto& before = snapshot.state;
        // The other tables a hit puts back (Reviewer #2903, check 4): a
        // recomputed definition or support bit the put-back lacks grows
        // the hit outside the trace states.
        {
            static const bool rows = std::getenv("AE_MEMO_UNCOVERED_ROWS") != nullptr;
            const auto compareTable = [&](const char* table, const std::optional<NodeBS>& cached,
                                          const std::optional<NodeBS>& fresh)
            {
                static const NodeBS empty;
                const NodeBS& c = cached ? *cached : empty;
                const NodeBS& f = fresh ? *fresh : empty;
                if (c == f)
                    return;
                changed = true;
                ++cells[table];
                // The other direction (Reviewer #2919): bits the put-back has
                // and the recomputation lacks. A reader after a hit stops at
                // this node and takes the put-back value.
                if (!f.contains(c))
                {
                    NodeBS extra = c;
                    extra.intersectWithComplement(f);
                    ++cells[std::string(table) + "-extra"];
                    std::string kinds;
                    bool open = false;
                    if (table[0] == 'm')
                    {
                        act::extraSupportBits += extra.count();
                        open = true;
                        kinds = "support";
                    }
                    else
                        for (NodeID id : extra)
                        {
                            // The call's own result: its RetPE rewrites it in
                            // the return component, or (no RetPE: external or
                            // no target) the first reader keeps the value, so
                            // it must cover the fill default.
                            const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
                            const SVFVar* ret = call ? call->getRetICFGNode()->getActualRet() : nullptr;
                            const char* kind = "other";
                            if (ret && ret->getId() == id)
                            {
                                bool rewritten = false;
                                for (const SVFStmt* stmt : call->getRetICFGNode()->getSVFStmts())
                                    if (const auto* pe = SVFUtil::dyn_cast<RetPE>(stmt); pe && pe->getLHSVar() == ret)
                                        rewritten = true;
                                const auto* value = SVFUtil::dyn_cast<ValVar>(ret);
                                if (rewritten)
                                    kind = "result_ret";
                                else if (value && before && adapter_.contains(*value))
                                {
                                    State filled = *before;
                                    const_cast<AbstractInterpretation*>(this)->assignValue(
                                        filled, adapter_.variable(*value),
                                        value->isPointer() ? Interval::bottom() : Interval::top(),
                                        value->isPointer() ? blackHoleAddressSet() : AddressSet::bottom());
                                    kind = filled.isSubsetOf(*before) == CheckResult::True ? "result_fill" : "result_other";
                                }
                                else
                                    kind = "result_other";
                            }
                            if (kind[0] == 'o')
                                ++act::extraOther;
                            else if (kind[7] == 'r')
                                ++act::extraResultRet;
                            else if (kind[7] == 'f')
                                ++act::extraResultFill;
                            else
                                ++act::extraResultOther;
                            if (kind[0] == 'o' || kind[7] == 'o')
                            {
                                open = true;
                                kinds += (kinds.empty() ? "" : ",") + std::to_string(id) + ":" + kind;
                            }
                        }
                    if (open)
                    {
                        ++cells[std::string(table) + "-extra-open"];
                        if (rows)
                        {
                            std::string ids;
                            unsigned shown = 0;
                            for (NodeID id : extra)
                                if (shown++ < 8)
                                    ids += (ids.empty() ? "" : ",") + std::to_string(id);
                            SVFUtil::errs() << "AE_MEMO_EXTRA_ROW arm=box head=" << head->getId() << " function="
                                            << (head->getFun() ? head->getFun()->getName() : std::string("-"))
                                            << " node=" << node->getId() << " table=" << table << " source="
                                            << snapshot.source << " extra=" << extra.count() << ":" << ids
                                            << " kinds=" << kinds << '\n';
                        }
                    }
                }
                if (c.contains(f))
                    return;
                grew = true;
                ++cells[std::string(table) + "-grew"];
                ++(table[0] == 'd' ? act::uncoveredDefined : act::uncoveredSupport);
                if (rows)
                {
                    NodeBS extra = f;
                    extra.intersectWithComplement(c);
                    std::string ids;
                    unsigned shown = 0;
                    for (NodeID id : extra)
                        if (shown++ < 8)
                            ids += (ids.empty() ? "" : ",") + std::to_string(id);
                    SVFUtil::errs() << "AE_MEMO_UNCOVERED_TABLE_ROW arm=box head=" << head->getId() << " function="
                                    << (head->getFun() ? head->getFun()->getName() : std::string("-"))
                                    << " node=" << node->getId() << " table=" << table << " source="
                                    << snapshot.source << " extra=" << extra.count() << ":" << ids << '\n';
                }
            };
            std::optional<NodeBS> freshDefined;
            if (const auto d = std::as_const(definedValues_).find(node); d != definedValues_.end())
                freshDefined = d->second;
            compareTable("defined", snapshot.defined, freshDefined);
            compareTable("memory-support", snapshot.support, actCheckSupport(node));
        }
        const auto live = abstractTrace_.find(node);
        if (live == abstractTrace_.end())
        {
            changed |= before.has_value();
            continue;
        }
        changed |= !before || !before->isIdenticalTo(live->second);
        bool uncovered = !before ? !live->second.isBottom() :
                live->second.isSubsetOf(*before) != CheckResult::True;
        // The return phase writes the call's result at the call node, after
        // the call component ran: compare the call states without it. Only
        // when every target has a body or there is none (an external model
        // may set the result during the call itself; Felix, v1-recheck.md).
        if (alignCallPhase && uncovered && before)
            if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
            {
                ++act::phaseConsidered;
                const SVFVar* actual = call->getRetICFGNode()->getActualRet();
                const auto* value = actual ? SVFUtil::dyn_cast<ValVar>(actual) : nullptr;
                const FunObjVar* direct = call->getCalledFunction();
                const auto& wtos = preAnalysis->getFuncToWTO();
                bool internal = true, external = false;
                std::size_t targets = 0;
                const auto check = [&](const FunObjVar* f)
                {
                    ++targets;
                    const bool body = f && !f->isDeclaration() && wtos.find(f) != wtos.end();
                    internal &= body;
                    external |= !body;
                };
                if (direct)
                    check(direct);
                else if (callGraph->hasIndCSCallees(call))
                    for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
                        check(callee);
                if (explain)
                {
                    SVFUtil::errs() << "AE_ACT_MEMO_PHASE call=" << call->getId() << " result="
                                    << (value ? (long)value->getId() : -1L) << " direct=" << (direct != nullptr)
                                    << " internal=" << internal << " targets=";
                    if (direct)
                        SVFUtil::errs() << direct->getName() << (direct->isDeclaration() ? "(decl)" : "");
                    else if (callGraph->hasIndCSCallees(call))
                        for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
                            SVFUtil::errs() << callee->getName() << (callee->isDeclaration() ? "(decl) " : " ");
                    SVFUtil::errs() << '\n';
                }
                bool resetCovers = false, noTargetDefault = false;
                if (value && adapter_.contains(*value))
                {
                    const Variable result = adapter_.variable(*value);
                    State cached = *before;
                    State fresh = live->second;
                    cached.resetValue(result);
                    fresh.resetValue(result);
                    resetCovers = fresh.isSubsetOf(cached) == CheckResult::True;
                    // An indirect call without targets runs nothing and has no
                    // RetPE. Its result's first reader installs the default at
                    // this node (fillUndefinedValue), after this component ran,
                    // so a put-back holds it and the fresh state does not yet.
                    // Align only when the fresh state lacks the result and the
                    // cached one holds exactly that default (Reviewer #2737),
                    // and only for a non-pointer result: its default is Top,
                    // initialized. The init mark is then the only difference.
                    // The Box interpreter makes no decision on it; the
                    // full-sparse relational interpreter reads it through
                    // numericalValueMayBeUninitialized (nativeValue), where an
                    // uninitialized value also reads as Top. A pointer's
                    // default has a Bottom interval, which nativeValue would
                    // read differently, so it stays unaligned. Revisit this if
                    // another reader of the init mark appears.
                    if (resetCovers && !direct && targets == 0 && !value->isPointer() &&
                            !live->second.hasValue(result))
                    {
                        State filled = *before;
                        const_cast<AbstractInterpretation*>(this)->assignValue(
                            filled, result, value->isPointer() ? Interval::bottom() : Interval::top(),
                            value->isPointer() ? blackHoleAddressSet() : AddressSet::bottom());
                        noTargetDefault = filled.isIdenticalTo(*before);
                    }
                }
                else
                    ++act::phaseNoValue;
                if (resetCovers)
                {
                    if (direct && internal)
                    {
                        ++act::phaseAligned;
                        uncovered = false;
                    }
                    else if (noTargetDefault)
                    {
                        ++act::phaseNoTargetDefault;
                        uncovered = false;
                    }
                    else if (direct)
                        ++act::phaseDirectExternal;
                    else
                    {
                        ++act::phaseIndirect;
                        act::phaseIndirectExternal += external;
                        act::phaseIndirectNoTargets += targets == 0;
                        act::phaseIndirectMulti += targets > 1;
                    }
                }
            }
        // V1 classification (Reviewer #2861): an uncovered row whose
        // recomputed state the domain's own leq places inside the cached
        // state once the cached initialized variables also admit the
        // uninitialized case. Variables whose numeric mark alone differs are
        // listed with their type; `address` means the address marks were
        // needed as well. The Box interpreter reads no init mark.
        bool initOnly = false;
        std::string initVars;
        if (uncovered && before)
        {
            State widened = *before;
            for (Variable variable : before->initializedVariables())
                if (live->second.numericalMayBeUninitialized(variable) &&
                        !before->numericalMayBeUninitialized(variable))
                {
                    widened.addUninitializedNumericalAlternative(variable);
                    const ValVar* var = adapter_.value(variable);
                    initVars += (initVars.empty() ? "" : ",") +
                                (var ? std::to_string(var->getId()) + (var->isPointer() ? ":ptr" : ":int")
                                     : std::string("content"));
                }
            initOnly = live->second.isSubsetOf(widened) == CheckResult::True;
            if (!initOnly)
            {
                for (Variable variable : before->initializedVariables())
                {
                    widened.addUninitializedNumericalAlternative(variable);
                    widened.addUninitializedAddressAlternative(variable);
                }
                initOnly = live->second.isSubsetOf(widened) == CheckResult::True;
                if (initOnly)
                    initVars += initVars.empty() ? "address" : ",address";
            }
        }
        if (uncovered)
        {
            ++(initOnly ? act::uncoveredInitOnly : act::uncoveredOther);
            static const bool rows = std::getenv("AE_MEMO_UNCOVERED_ROWS") != nullptr;
            if (rows)
                SVFUtil::errs() << "AE_MEMO_UNCOVERED_ROW arm=box head=" << head->getId() << " function="
                                << (head->getFun() ? head->getFun()->getName() : std::string("-"))
                                << " node=" << node->getId() << " init_only=" << initOnly
                                << " vars=" << (initVars.empty() ? "-" : initVars) << '\n';
        }
        if (!before || !before->isIdenticalTo(live->second))
            ++cells["trace"];
        if (uncovered)
            ++cells["trace-grew"];
        grew |= uncovered;
        // AE_ACT_MEMO_NARROW (diagnostic): name the node behind each covered
        // change, so a narrower count can be split by node kind.
        static const bool narrowExplain = std::getenv("AE_ACT_MEMO_NARROW") != nullptr;
        if (narrowExplain && !uncovered && before && !before->isIdenticalTo(live->second))
        {
            const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
            bool onlyResult = false;
            if (call)
                if (const auto* value = call->getRetICFGNode()->getActualRet()
                                        ? SVFUtil::dyn_cast<ValVar>(call->getRetICFGNode()->getActualRet()) : nullptr)
                    if (adapter_.contains(*value))
                    {
                        State cached = *before;
                        State fresh = live->second;
                        cached.resetValue(adapter_.variable(*value));
                        fresh.resetValue(adapter_.variable(*value));
                        onlyResult = cached.isIdenticalTo(fresh);
                    }
            SVFUtil::errs() << "AE_ACT_MEMO_NARROW head=" << head->getId() << " node=" << node->getId()
                            << " kind=" << (int)node->getNodeKind() << " call=" << (call != nullptr)
                            << " only_result=" << onlyResult << " source=" << snapshot.source << '\n';
        }
        if (explain && uncovered && explained.emplace(head->getId(), node->getId()).second)
            SVFUtil::errs() << "AE_ACT_MEMO_EXPLAIN head=" << head->getId()
                            << " node=" << node->getId() << " source=" << snapshot.source
                            << " init_only=" << initOnly
                            << " cached=" << (before ? before->toString() : "absent")
                            << " recomputed=" << live->second.toString() << '\n';
    }
    return {changed, grew};
}


bool AbstractInterpretation::actHitUsable(const ICFGWTOComp* comp, const ICFGNode* head)
{
    if (!act::on || act::stack.empty())
        return true;
    ovl::Frame* frame = ovl::on ? ovl::resolve(head->getId()) : nullptr;
    ovl::Frame* prev = nullptr; // item 6: frames are reused in place; the previous activation is the frame itself
    std::uint64_t memoRun = act::lastRunOf(head->getId());
    if (frame)
    {
        std::lock_guard<std::mutex> guard(frame->mutex);
        if (!ovl::headValidLocked(frame, head->getId(), memoRun))
            return false;
    }
    std::vector<const ICFGNode*> nodes;
    collectNodes(comp, nodes);
    const auto prevHas = [&](const ICFGNode* node)
    {
        return ovlPrevHas(*this, prev, node, [&](const ICFGNode* n)
        {
            return abstractTrace_.count(n) || definedValues_.count(n);
        });
    };
    // AE_ACT_EMPTY_REFUSE_EVERY=<n> (test): refuse every n-th hit, so fixtures
    // exercise the refusal path. A natural refusal needs a run that misses
    // without reaching a node an earlier run reached, which small programs
    // rarely produce because a callee's entry joins every live call site.
    static const unsigned long refuseEvery = []
    {
        const char* text = std::getenv("AE_ACT_EMPTY_REFUSE_EVERY");
        return text ? std::strtoul(text, nullptr, 10) : 0UL;
    }();
    if (refuseEvery && ++act::hitCandidates % refuseEvery == 0)
    {
        ++act::hitRefused;
        ++act::forcedRefusals;
        return false;
    }
    for (const ICFGNode* node : nodes)
    {
        // A component node is live before its component runs when the caller
        // copied the call state into a ret node (handleFunCall). Put-back
        // would keep that copy, which lacks the callee's flow (the return
        // clobber of v2.3 e02a0d45), so recompute.
        if (hasAbsState(node))
        {
            ++act::liveRefused;
            static const bool byHead = std::getenv("AE_MEMO_HEADS_ALL") != nullptr;
            if (byHead)
            {
                std::lock_guard<std::mutex> guard(act::liveByHeadMutex);
                auto& entry = act::liveByHead[head->getId()];
                if (entry.first.empty())
                    entry.first = head->getFun() ? head->getFun()->getName() : "?";
                ++entry.second;
            }
            if (act::liveRefused <= 10 && std::getenv("AE_ACT_EMPTY_VERBOSE"))
                std::fprintf(stderr, "AE_ACT_EMPTY_LIVE_REFUSED head=%u node=%u kind=%d fun=%s\n", head->getId(),
                             node->getId(), (int)node->getNodeKind(),
                             node->getFun() ? node->getFun()->getName().c_str() : "?");
            return false;
        }
        if (frame)
        {
            // Item 6: a node valid in the previous activation holds the memo run's tables (it ran there or a hit
            // carried it), with their producer.
            if (ovl::stampAt(frame, node->getId()) == frame->prevRun &&
                    ovl::producerAt(frame, node->getId()) != memoRun)
            {
                ++act::hitRefused;
                return false;
            }
            continue;
        }
        const auto found = actRetired_.find(node);
        // Only top-level components of a body are memoized, so every table of
        // a component node comes from a run of that component, and a producer
        // other than the memo run is an earlier run: the memo run never
        // reached the node. Put-back cannot reproduce that, so recompute.
        if (found != actRetired_.end() && found->second.producer != memoRun)
        {
            ++act::hitRefused;
            const bool afterEmpty = head->getId() < act::lastRunEmpty.size() && act::lastRunEmpty[head->getId()];
            act::refusedAfterEmptyRun += afterEmpty;
            if (act::hitRefused <= 10 && std::getenv("AE_ACT_EMPTY_VERBOSE"))
                std::fprintf(stderr, "AE_ACT_EMPTY_REFUSED head=%u node=%u producer=%llu memo_run=%llu act=%llu last_run_empty=%d fun=%s\n",
                             head->getId(), node->getId(), (unsigned long long)found->second.producer,
                             (unsigned long long)memoRun, (unsigned long long)act::stack.back(), afterEmpty ? 1 : 0,
                             head->getFun() ? head->getFun()->getName().c_str() : "?");
            return false;
        }
    }
    return true;
}

namespace m4
{
std::mutex mutex;
std::unordered_map<const ICFGWTOComp*, bool> shared; // per component, fixed by the call graph
std::atomic<std::uint64_t> candidates{0}; // hits that passed every key check
std::atomic<std::uint64_t> forced{0};     // of these, components reaching a shared callee
// C: calls whose return site lies outside the component, per component.
std::unordered_map<const ICFGWTOComp*, std::vector<std::pair<const CallICFGNode*,
    std::vector<const FunObjVar*>>>> split;
std::uint64_t splitForced = 0; // hits refused: a callee's last activation came from elsewhere
} // namespace m4

bool AbstractInterpretation::entryCallerOnly()
{
    static const bool on = []
    {
        const char* text = std::getenv("AE_ENTRY_CALLER");
        return text && std::atoi(text) > 0;
    }();
    return on && actEmptyOn();
}

bool AbstractInterpretation::cSameRules()
{
    static const bool on = entryCallerOnly() && std::getenv("AE_OVL") != nullptr &&
                           std::getenv("AE_C_ASYM") == nullptr;
    return on;
}

bool AbstractInterpretation::entryJoins(const ICFGNode* entry, const ICFGNode* callSite)
{
    if (!entryCallerOnly())
        return true;
    // -ae-context-depth: a post-pass root's Top entry joins no call site (it covers them all).
    if (capOn() && capTopEntry(entry))
        return false;
    const ComponentContext& context = callContext();
    static const bool recEntryAll = std::getenv("AE_REC_ENTRY_ALL") != nullptr;
    if (context.empty() || !context.back())
    {
        // A root's empty call string (main, or a post-pass root): the root's own entry has no activating site. Another
        // member of a recursive root's SCC is entered through a skipped back call, so like any recursive entry it
        // joins the call sites inside its SCC only; its outside callers run in their own activations (under the
        // post-pass they have no frame at all: Room #4956, regress ctxdepth/rec_root_member).
        if (!recEntryAll && isRecursiveFun(entry->getFun()))
            return preAnalysis->getPointerAnalysis()->inSameCallGraphSCC(callSite->getFun(), entry->getFun());
        return true;
    }
    if (isRecursiveFun(entry->getFun()))
    {
        // A recursive callee's entry joins its activating site and the call sites
        // inside its own call-graph SCC (the recursion's back calls, in shared
        // tables); other callers' sites are read by their own activations (Room
        // #4050, #4063, #4075). AE_REC_ENTRY_ALL=1 restores the join over every
        // call site, which reads frames off the activation chain.
        static const bool all = std::getenv("AE_REC_ENTRY_ALL") != nullptr;
        if (all || callSite == context.back())
            return true;
        return preAnalysis->getPointerAnalysis()->inSameCallGraphSCC(callSite->getFun(), entry->getFun());
    }
    return callSite == context.back();
}

thread_local Set<const ICFGNode*> AbstractInterpretation::cKeyInside_;

void AbstractInterpretation::cKeyBegin(const ICFGWTOComp* comp)
{
    cKeyInside_.clear();
    if (!entryCallerOnly() || SVFUtil::isa<ICFGSingletonWTO>(comp))
        return;
    std::vector<const ICFGNode*> nodes;
    collectNodes(comp, nodes);
    cKeyInside_.insert(nodes.begin(), nodes.end());
}

bool AbstractInterpretation::cKeySkipsCalleeOutput(const ICFGNode* node) const
{
    const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node);
    return ret && cKeyInside_.count(ret->getCallICFGNode());
}

bool AbstractInterpretation::memoSharedCalleeMiss(const ICFGWTOComp* comp, const ICFGNode* head)
{
    static const int mode = []
    {
        const char* text = std::getenv("AE_MEMO_SHARED_MISS");
        return text ? std::atoi(text) : -1;
    }();
    const bool on = mode > 0 || (mode < 0 && actEmptyOn());
    // The merged engine (k = 0, v2.5 as tagged) never refuses here: skip the closure walk.
    if (!on && !entryCallerOnly())
        return false;
    bool shared = false;
    {
        std::lock_guard<std::mutex> lock(m4::mutex);
        const auto found = m4::shared.find(comp);
        if (found != m4::shared.end())
            shared = found->second;
        else
        {
            // Every function the component can call, transitively, through
            // direct calls and Andersen's indirect targets. Functions without
            // a WTO (external models) have no entry join.
            std::vector<const ICFGNode*> own;
            collectNodes(comp, own);
            const Set<const ICFGNode*> inside(own.begin(), own.end());
            const auto& wtos = preAnalysis->getFuncToWTO();
            std::set<const FunObjVar*> reach;
            std::vector<const FunObjVar*> pending;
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
            for (const ICFGNode* node : own)
                calls(node);
            while (!pending.empty())
            {
                const FunObjVar* fun = pending.back();
                pending.pop_back();
                std::vector<const ICFGNode*> body;
                for (const ICFGWTOComp* top : wtos.find(fun)->second->getWTOComponents())
                    collectNodes(top, body);
                for (const ICFGNode* node : body)
                    calls(node);
            }
            // A call back into the component's own function is shared as well.
            shared = reach.count(head->getFun()) != 0;
            for (const FunObjVar* fun : reach)
            {
                if (shared)
                    break;
                // Under C a non-recursive entry joins only its activating call site,
                // which the component's own key covers. A recursive entry joins its
                // activating site and the sites in its own SCC (entryJoins, Room
                // #4050); this check still treats it as joining every site outside
                // the component, which only forces more misses (conservative).
                if (entryCallerOnly() && !isRecursiveFun(fun))
                    continue;
                for (const ICFGEdge* edge : icfg->getFunEntryICFGNode(fun)->getInEdges())
                    if (SVFUtil::isa<CallCFGEdge>(edge) && !inside.count(edge->getSrcNode()) &&
                            !reach.count(edge->getSrcNode()->getFun()))
                    {
                        shared = true;
                        break;
                    }
            }
            m4::shared.emplace(comp, shared);
            // C: a hit skips the component's calls. A return site outside the
            // component then reads the callee exits as they stand.
            auto& split = m4::split[comp];
            for (const ICFGNode* node : own)
            {
                const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
                if (!call || inside.count(call->getRetICFGNode()))
                    continue;
                std::vector<const FunObjVar*> callees;
                if (const FunObjVar* callee = call->getCalledFunction())
                    callees.push_back(callee);
                else if (callGraph->hasIndCSCallees(call))
                    for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
                        callees.push_back(callee);
                callees.erase(std::remove_if(callees.begin(), callees.end(), [&](const FunObjVar* f)
                {
                    return !f || f->isDeclaration() || wtos.find(f) == wtos.end();
                }), callees.end());
                if (!callees.empty())
                    split.emplace_back(call, std::move(callees));
            }
        }
    }
    ++m4::candidates;
    if (shared)
        ++m4::forced;
    if (on && shared)
        return true;
    // Under C those exits cover this call site only if each callee last ran
    // from it, in this context: otherwise recompute, which reruns the calls.
    if (entryCallerOnly())
    {
        std::lock_guard<std::mutex> lock(m4::mutex);
        // A split callee outside the overlays refuses the hit at every thread
        // count (below; Boss #4163); above one thread the last contexts are not
        // kept anyway (no commit order).
        // Overlays (step 2): a hit moves the previous activation's record for
        // each of the component's calls, so a return site outside the
        // component reads the callee exit that the memo run produced. Only a
        // callee in shared slots (recursive) still needs its last context.
        // AE_OVL_SPLIT_REFUSE (A/B test): keep the step-1 refusal for split
        // calls whose callee runs in an overlay.
        static const bool refuseSplit = std::getenv("AE_OVL_SPLIT_REFUSE") != nullptr;
        const bool overlay = ovlHead(head) && !refuseSplit;
        bool served = false;
        for (const auto& [call, callees] : m4::split[comp])
        {
            ComponentContext want = callContext();
            want.push_back(call);
            for (const FunObjVar* callee : callees)
            {
                if (overlay && ovlCallee(callee))
                {
                    served = true;
                    continue;
                }
                // Under C a split callee outside the overlays (recursive, or a head in
                // the shared slots) refuses the hit at every thread count, so the
                // one-thread baseline gets no reuse the parallel run lacks (Boss #4163).
                // AE_C_ASYM=1 restores the one-thread last-context path (A/B).
                if (cSameRules() || pre::threads() > 1)
                {
                    ++m4::splitForced;
                    return true;
                }
                const auto last = lastActivationContext_.find(callee);
                if (last == lastActivationContext_.end() || last->second != want)
                {
                    ++m4::splitForced;
                    return true;
                }
            }
        }
        ovl::splitOverlay += served;
    }
    return false;
}

void AbstractInterpretation::actCovered(const ICFGWTOComp* comp)
{
    if (!act::on || act::stack.empty())
        return;
    const auto* singleton = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp);
    const ICFGNode* head = singleton ? singleton->getICFGNode()
                           : SVFUtil::cast<ICFGCycleWTO>(comp)->head()->getICFGNode();
    ovl::Frame* frame = ovl::on ? ovl::resolve(head->getId()) : nullptr;
    if (frame)
    {
        actCoveredOverlay(comp, head, frame);
        return;
    }
    const std::uint64_t memoRun = act::lastRunOf(head->getId());
    ++act::hits;
    {
        std::lock_guard<std::mutex> guard(act::parentMutex);
        const std::uint64_t now = act::stack.back();
        const std::uint64_t memoParent = memoRun < act::parentOf.size() ? act::parentOf[memoRun] : 0;
        const std::uint64_t nowParent = now < act::parentOf.size() ? act::parentOf[now] : 0;
        if (memoRun == now)
            ++act::hitRoot;
        else
            ++(memoParent == nowParent ? act::hitSameParent : act::hitOtherParent);
    }
    std::vector<const ICFGNode*> nodes;
    collectNodes(comp, nodes);
    for (const ICFGNode* node : nodes)
    {
        // actHitUsable refused every hit with a live component node.
        if (hasAbsState(node))
        {
            ++act::memoLive;
            std::fprintf(stderr, "AE_ACT_EMPTY: live component node on a hit (head=%u node=%u)\n",
                         head->getId(), node->getId());
            std::abort();
        }
        const auto found = actRetired_.find(node);
        if (found == actRetired_.end())
            continue;
        // P1 (Room #1763): only states of the run the memo entry describes.
        // actHitUsable turned every other hit into a miss (Room #1893).
        if (found->second.producer != memoRun)
        {
            ++act::memoMismatch;
            std::fprintf(stderr, "AE_ACT_EMPTY: refused put-back on a hit (head=%u node=%u producer=%llu memo_run=%llu)\n",
                         head->getId(), node->getId(), (unsigned long long)found->second.producer,
                         (unsigned long long)memoRun);
            std::abort();
        }
        actPut(node, found->second);
        actRetired_.erase(found);
        ++act::memoPut;
    }
    // The rest of the W set: values the component writes at nodes outside it,
    // such as a ret's call result at its call node. Each comes back from the
    // retired table of that node, written by the run the memo entry describes,
    // unless this activation has already written it.
    // A cache shared by the tasks (step 4); entries are never erased.
    std::unique_lock<std::mutex> outsideLock(actOutsideMutex());
    auto outside = actOutside_.find(comp);
    if (outside == actOutside_.end())
    {
        std::vector<std::pair<const ValVar*, const ICFGNode*>> writes;
        const std::set<const ICFGNode*> own(nodes.begin(), nodes.end());
        for (const ICFGNode* node : nodes)
        {
            std::vector<std::pair<const ValVar*, const ICFGNode*>> one;
            actOutsideWrites(node, one);
            for (const auto& write : one)
                if (!own.count(write.second))
                    writes.push_back(write);
            if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
                if (!own.count(call->getRetICFGNode()))
                    ++act::outsideRetSite;
        }
        outside = actOutside_.emplace(comp, std::move(writes)).first;
    }
    outsideLock.unlock();
    for (const auto& [var, at] : outside->second)
    {
        if (hasAbsValue(var, at))
        {
            ++act::outsideLive;
            continue;
        }
        if (!hasAbsState(at))
        {
            ++act::outsideNoState;
            continue;
        }
        const auto retired = actRetired_.find(at);
        if (retired == actRetired_.end())
        {
            ++act::outsideNoRetired;
            continue;
        }
        if (actPutValue(at, var, retired->second))
            ++act::outsidePut;
        else
            ++act::outsideMismatch;
    }
}

void AbstractInterpretation::actCoveredOverlay(const ICFGWTOComp* comp, const ICFGNode* head, void* current)
{
    // A put-back: its reads are not a transfer's (AE_READ_CHECK).
    readcheck::Mute readCheckMute;
    auto* frame = static_cast<ovl::Frame*>(current);
    // Item 6 (in-place frames): the frame's previous activation holds the head's result; a hit restamps it into
    // this activation. No tables are copied, and the memo input stays in the frame.
    std::unique_lock<std::mutex> frameLock(frame->mutex);
    std::uint64_t memoRun = 0;
    if (!ovl::headValidLocked(frame, head->getId(), memoRun))
    {
        std::fprintf(stderr, "AE_OVL: hit without a previous run (head=%u)\n", head->getId());
        std::abort();
    }
    const std::uint64_t prevRun = frame->prevRun;
    frame->headRun[head->getId()] = {memoRun, frame->id};
    ++act::hits;
    ++ovl::hitsFromPrev;
    if (ovl::strict)
    {
        const auto memo = frame->memo.find(head->getId());
        const std::uint64_t stored = memo == frame->memo.end() ? UINT64_MAX
                                     : static_cast<OvlMemo*>(memo->second.get())->run;
        if (stored != memoRun)
        {
            ++ovl::inputRunMismatch;
            std::fprintf(stderr, "AE_OVL_STRICT: hit at head %u puts back run %llu, memo input from run %lld\n",
                         head->getId(), (unsigned long long)memoRun,
                         stored == UINT64_MAX ? -1LL : (long long)stored);
            std::abort();
        }
    }
    // The component's calls did not run: their callee frames, valid in the previous activation, stay valid for
    // return sites outside the component.
    std::vector<const ICFGNode*> nodes;
    collectNodes(comp, nodes);
    for (const ICFGNode* node : nodes)
        if (SVFUtil::isa<CallICFGNode>(node))
            for (auto it = frame->records.lower_bound({node->getId(), INT32_MIN});
                    it != frame->records.end() && it->first.first == node->getId(); ++it)
                if (it->second->ownerRun == prevRun)
                {
                    it->second->ownerRun = frame->id;
                    ++ovl::recordsMoved;
                }
    frameLock.unlock();
    static const bool shadow = !cSameRules() || std::getenv("AE_OVL_SHADOW") != nullptr;
    if (shadow && ovl::strict && pre::threads() <= 1)
    {
        auto& last = ovl::shadowLast[head->getId()];
        ovl::hitsCContext += last == callContext();
        last = callContext();
    }
    for (const ICFGNode* node : nodes)
    {
        if (hasAbsState(node))
        {
            ++act::memoLive;
            std::fprintf(stderr, "AE_OVL: live component node on a hit (head=%u node=%u)\n",
                         head->getId(), node->getId());
            std::abort();
        }
        if (ovl::resolve(node->getId()) != frame)
        {
            std::fprintf(stderr, "AE_OVL: component node %u outside the head's frame\n", node->getId());
            std::abort();
        }
        const std::size_t local = ovl::localOf[node->getId()];
        const std::uint64_t at = frame->stamp[local].load(std::memory_order_acquire);
        if (at == frame->id)
        {
            // Touched in this activation before the hit, without a state (e.g. the head's merge left other tables):
            // the memo run's tables are the previous generation. Put its state and defined values back over them,
            // as the put-back from a previous frame did (actTake/actPut).
            if (frame->prevStamp[local].load(std::memory_order_acquire) != prevRun)
                continue;
            ActTables taken;
            {
                ovl::PrevGen prevGen(frame);
                const auto state = abstractTrace_.find(node);
                if (state != abstractTrace_.end())
                    taken.state.emplace(state->second);
                const auto defined = definedValues_.find(node);
                if (defined != definedValues_.end())
                    taken.defined.emplace(defined->second);
                // AE_DET_STRICT (Boss #7819): the memo run's memory-definition support too, so the node ends with
                // the memo run's tables, as a recompute from the identical input would leave them.
                if (detStrict())
                    actPeekSupport(node, taken);
            }
            if (!taken.state && !taken.defined)
                continue;
            if (detStrict() && !taken.support)
                actDropSupport(node);
            if (ovl::producerAt(frame, node->getId()) != memoRun)
            {
                ++act::memoMismatch;
                std::fprintf(stderr, "AE_OVL: put-back from another run (head=%u node=%u memo_run=%llu)\n",
                             head->getId(), node->getId(), (unsigned long long)memoRun);
                std::abort();
            }
            actPut(node, taken);
            ++act::memoPut;
            ++ovl::touchedPut;
            continue;
        }
        if (at != prevRun)
            continue; // not written by the memo run: absent, as in a fresh frame
        const std::uint64_t producer = ovl::producerAt(frame, node->getId());
        if (producer != memoRun)
        {
            ++act::memoMismatch;
            std::fprintf(stderr, "AE_OVL: put-back from another run (head=%u node=%u producer=%llu memo_run=%llu)\n",
                         head->getId(), node->getId(), (unsigned long long)producer,
                         (unsigned long long)memoRun);
            std::abort();
        }
        frame->stamp[local].store(frame->id, std::memory_order_release);
        ++act::memoPut;
    }
    // Values the component writes at nodes outside it come from the previous activation's tables at those nodes,
    // unless this activation wrote them: in place, that is the node's previous generation, if the previous
    // activation wrote it. A cache shared by the tasks (step 4); entries are never erased.
    std::unique_lock<std::mutex> outsideLock(actOutsideMutex());
    auto outside = actOutside_.find(comp);
    if (outside == actOutside_.end())
    {
        std::vector<std::pair<const ValVar*, const ICFGNode*>> writes;
        const std::set<const ICFGNode*> own(nodes.begin(), nodes.end());
        for (const ICFGNode* node : nodes)
        {
            std::vector<std::pair<const ValVar*, const ICFGNode*>> one;
            actOutsideWrites(node, one);
            for (const auto& write : one)
                if (!own.count(write.second))
                    writes.push_back(write);
        }
        outside = actOutside_.emplace(comp, std::move(writes)).first;
    }
    outsideLock.unlock();
    for (const auto& [var, at] : outside->second)
    {
        if (hasAbsValue(var, at))
        {
            ++act::outsideLive;
            continue;
        }
        if (!hasAbsState(at))
        {
            ++act::outsideNoState;
            continue;
        }
        ovl::Frame* atFrame = ovl::resolve(at->getId());
        if (atFrame != frame || ovl::prevStampAt(frame, at->getId()) != prevRun)
        {
            ++act::outsideNoRetired;
            continue;
        }
        ActTables source;
        {
            ovl::PrevGen prevGen(frame);
            const auto state = abstractTrace_.find(at);
            if (state != abstractTrace_.end())
                source.state.emplace(state->second);
            const auto defined = definedValues_.find(at);
            if (defined != definedValues_.end())
                source.defined.emplace(defined->second);
        }
        if (!source.state && !source.defined)
        {
            ++act::outsideNoRetired;
            continue;
        }
        if (actPutValue(at, var, source))
            ++act::outsidePut;
        else
            ++act::outsideMismatch;
    }
}

void AbstractInterpretation::actOutsideWrites(const ICFGNode* node,
        std::vector<std::pair<const ValVar*, const ICFGNode*>>& out)
{
    // The writes of the sparse preNodeSets: a value is written at its raw
    // definition node, which can differ from the node that writes it.
    const auto add = [&](const SVFVar* operand)
    {
        const auto* var = operand ? SVFUtil::dyn_cast<ValVar>(operand) : nullptr;
        if (var && var->getICFGNode() && var->getICFGNode() != node)
            out.emplace_back(var, var->getICFGNode());
    };
    for (const SVFStmt* statement : node->getSVFStmts())
        if (!SVFUtil::isa<StoreStmt>(statement))
            add(statement->getDstNode());
    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
        add(call->getRetICFGNode()->getActualRet());
    else if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
        add(ret->getActualRet());
    else if (const auto* entry = SVFUtil::dyn_cast<FunEntryICFGNode>(node))
        for (const SVFVar* parameter : entry->getFormalParms())
            add(parameter);
}

bool AbstractInterpretation::actPutValue(const ICFGNode* at, const ValVar* var, const ActTables& retired)
{
    if (!adapter_.contains(*var))
        return false;
    const SVF::Variable key = adapter_.variable(*var);
    const bool valued = retired.state && retired.state->hasValue(key);
    const bool defined = retired.defined && retired.defined->test(var->getId());
    if (!valued && !defined)
        return false;
    State& live = ensureState(at);
    if (valued)
        live.assignValueFrom(key, *retired.state, key);
    if (defined)
        definedValues_[at].set(var->getId());
    return true;
}

void AbstractInterpretation::actFinish()
{
    if (!m4::shared.empty())
    {
        std::size_t shared = 0;
        for (const auto& [comp, flag] : m4::shared)
            shared += flag;
        const char* text = std::getenv("AE_MEMO_SHARED_MISS");
        const bool on = text ? std::atoi(text) > 0 : act::on;
        std::fprintf(stderr, "AE_MEMO_M4 %s candidates=%llu shared_hits=%llu shared_components=%zu checked_components=%zu "
                     "split_refused=%llu\n",
                     on ? "forced" : "off", (unsigned long long)m4::candidates.load(),
                     (unsigned long long)m4::forced.load(), shared, m4::shared.size(),
                     (unsigned long long)m4::splitForced);
    }
    if (!act::on)
        return;
    for (auto& [node, tables] : actRetired_)
        if (!hasAbsState(node))
        {
            actPut(node, tables);
            ++act::finishPut;
        }
    actRetired_.clear();
    std::fprintf(stderr, "AE_ACT_EMPTY_P1 hits=%llu hits_refused=%llu live_refused=%llu forced=%llu after_empty_run=%llu "
                 "empty_runs=%llu covered_refusals=%llu\n",
                 (unsigned long long)act::hits, (unsigned long long)act::hitRefused,
                 (unsigned long long)act::liveRefused, (unsigned long long)act::forcedRefusals,
                 (unsigned long long)act::refusedAfterEmptyRun, (unsigned long long)act::emptyRuns,
                 (unsigned long long)act::memoMismatch);
    if (std::getenv("AE_MEMO_CALL_PHASE"))
        std::fprintf(stderr, "AE_MEMO_CALL_PHASE_SUMMARY considered=%llu aligned_direct=%llu "
                     "aligned_no_target_default=%llu "
                     "indirect_unaligned=%llu indirect_external=%llu indirect_no_targets=%llu "
                     "indirect_multi=%llu direct_external_unaligned=%llu no_result=%llu\n",
                     (unsigned long long)act::phaseConsidered, (unsigned long long)act::phaseAligned,
                     (unsigned long long)act::phaseNoTargetDefault,
                     (unsigned long long)act::phaseIndirect, (unsigned long long)act::phaseIndirectExternal,
                     (unsigned long long)act::phaseIndirectNoTargets, (unsigned long long)act::phaseIndirectMulti,
                     (unsigned long long)act::phaseDirectExternal, (unsigned long long)act::phaseNoValue);
    if (act::uncoveredInitOnly || act::uncoveredOther || act::uncoveredDefined || act::uncoveredSupport)
        std::fprintf(stderr, "AE_MEMO_UNCOVERED_KINDS init_only=%llu other=%llu defined_grew=%llu support_grew=%llu\n",
                     (unsigned long long)act::uncoveredInitOnly, (unsigned long long)act::uncoveredOther,
                     (unsigned long long)act::uncoveredDefined, (unsigned long long)act::uncoveredSupport);
    if (std::getenv("AE_MEMO_HEAD_HITS"))
    {
        std::lock_guard<std::mutex> guard(headProbeMutex);
        for (const auto& [head, counts] : headProbes)
            std::fprintf(stderr, "AE_MEMO_HEAD_HITS head=%u hits=%llu misses=%llu counter_only=%llu\n", head,
                         (unsigned long long)counts[0], (unsigned long long)counts[1],
                         (unsigned long long)counts[2]);
    }
    if (std::getenv("AE_MEMO_COUNTER_MISSES") || std::getenv("AE_MEMO_HEAD_HITS"))
        std::fprintf(stderr, "AE_MEMO_COUNTER_MISSES gep_only=%llu layout_only=%llu both=%llu\n",
                     (unsigned long long)act::counterMissGep, (unsigned long long)act::counterMissLayout,
                     (unsigned long long)act::counterMissBoth);
    if (act::extraResultRet || act::extraResultFill || act::extraResultOther || act::extraOther ||
            act::extraSupportBits)
        std::fprintf(stderr, "AE_MEMO_EXTRA_KINDS defined_result_ret=%llu defined_result_fill=%llu "
                     "defined_result_other=%llu defined_other=%llu support_bits=%llu\n",
                     (unsigned long long)act::extraResultRet, (unsigned long long)act::extraResultFill,
                     (unsigned long long)act::extraResultOther, (unsigned long long)act::extraOther,
                     (unsigned long long)act::extraSupportBits);
    if (std::getenv("AE_MEMO_HEADS_ALL"))
        for (const auto& [head, entry] : act::liveByHead)
            std::fprintf(stderr, "AE_ACT_LIVE_REFUSED_HEAD head=%u function=%s count=%llu\n", head,
                         entry.first.c_str(), (unsigned long long)entry.second);
    std::fprintf(stderr, "AE_ACT_HIT_CASES same_parent=%llu other_parent=%llu same_activation=%llu\n",
                 (unsigned long long)act::hitSameParent, (unsigned long long)act::hitOtherParent,
                 (unsigned long long)act::hitRoot);
    std::fprintf(stderr, "AE_ACT_EMPTY_OUTSIDE put=%llu live=%llu no_state=%llu no_retired=%llu "
                 "no_value=%llu call_ret_site_outside=%llu\n",
                 (unsigned long long)act::outsidePut, (unsigned long long)act::outsideLive,
                 (unsigned long long)act::outsideNoState, (unsigned long long)act::outsideNoRetired,
                 (unsigned long long)act::outsideMismatch, (unsigned long long)act::outsideRetSite);
    std::fprintf(stderr, "AE_ACT_EMPTY activations=%llu recursive_skipped=%llu retired=%llu memo_put=%llu "
                 "memo_live=%llu memo_mismatch=%llu finish_put=%llu\n",
                 (unsigned long long)act::activations, (unsigned long long)act::skippedRecursive,
                 (unsigned long long)act::retired, (unsigned long long)act::memoPut,
                 (unsigned long long)act::memoLive, (unsigned long long)act::memoMismatch,
                 (unsigned long long)act::finishPut);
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
    if (pre::accessOn)
        std::fprintf(stderr, "AE_PRE_ACCESS checks=%llu untasked=%llu boundary=%llu misses=%llu enclosing_misses=%llu\n",
                     (unsigned long long)accessChecks.load(), (unsigned long long)accessUntasked.load(),
                     (unsigned long long)accessBoundary.load(), (unsigned long long)accessMisses.load(),
                     (unsigned long long)accessEnclosingMisses.load());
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
    const bool callerOnly = preEntryCallerSets_ && SVFUtil::isa<FunEntryICFGNode>(node);
    // -ae-dep-order (D-071, D-072): a block member reads its block's first node; a block's first node reads its
    // CD parent branch nodes and, if its block post-dominates the entry block, the function entry. Nothing else
    // from the control flow: the merge reads no predecessor state. Function entries keep their call-site reads.
    if (depControlled(node))
    {
        if (const ICFGNode* first = depCtl_->entryOf(node))
            reads.set(first->getId());
        else if (const DepControl::Parents* parents = depCtl_->parents(node))
        {
            if (parents->fromEntry)
                reads.set(icfg->getFunEntryICFGNode(node->getFun())->getId());
            const auto back = wpoBackEdges_.find(node);
            for (const IntraCFGEdge* edge : parents->edges)
            {
                const ICFGNode* carrier = nullptr;
                if (back != wpoBackEdges_.end())
                    for (const auto& [carried, head] : back->second)
                        if (carried == edge)
                            carrier = head;
                // AE_WPO_A (c′): a later branch's edge is read from the loop head that evaluates it each pass.
                reads.set(carrier ? carrier->getId() : edge->getSrcNode()->getId());
            }
        }
    }
    else
        for (const ICFGEdge* edge : node->getInEdges())
            if (!callerOnly || !SVFUtil::isa<CallCFGEdge>(edge))
                reads.set(edge->getSrcNode()->getId());
    // AE_WPO_A (c′): a loop head evaluates the edges its body's first nodes read from it: their branch states.
    if (const auto carried = wpoCarried_.find(node); carried != wpoCarried_.end())
        for (const IntraCFGEdge* edge : carried->second)
            reads.set(edge->getSrcNode()->getId());
    // A phi tests each incoming node's state (reached, branch feasible: updateStateOnPhi). Under v1.10 those nodes
    // are in-edge sources or before them; the dependence order names them (step_other_function at t1, 21 Dec).
    if (depCtl_ && !preDugMode_)
        for (const SVFStmt* statement : node->getSVFStmts())
            if (const auto* phi = SVFUtil::dyn_cast<PhiStmt>(statement))
                for (u32_t i = 0; i < phi->getOpVarNum(); ++i)
                    reads.set(phi->getOpICFGNode(i)->getId());
    if (preDugMode_)
        return;
    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
    {
        // handleFunCall copies the call's state to its return site.
        const ICFGNode* ret = call->getRetICFGNode();
        reads.set(ret->getId());
        writes.set(ret->getId());
    }
    if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
        reads.set(ret->getCallICFGNode()->getId());
    // Under -ae-dep-order sizes arrive on the meta routes (D-072), so the legacy read of every variable-size base's
    // allocation and size operands is not needed (Reviewer DAG-AUDIT row 11).
    if (!RelationalOptions::DepOrder())
        preAddAllocationSizeReads(node, reads);
}

void AbstractInterpretation::preEntrySiteReads(const ICFGNode* entry, const ICFGNode* site, NodeBS& reads)
{
    (void)entry;
    reads.set(site->getId());
}

void AbstractInterpretation::preAddAllocationSizeReads(const ICFGNode* node, NodeBS& reads)
{
    auto* pta = preAnalysis->getPointerAnalysis();
    // getAllocaInstByteSize evaluates each size operand at the allocation node;
    // the sparse engines read it at the operand's definition node.
    const auto sizeReads = [&](const BaseObjVar* base) -> const NodeBS&
    {
        const auto found = preSizeReads_.find(base->getId());
        if (found != preSizeReads_.end())
            return found->second;
        NodeBS& nodes = preSizeReads_[base->getId()];
        if (const ICFGNode* allocation = base->getICFGNode())
            for (const SVFStmt* statement : allocation->getSVFStmts())
                if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(statement))
                {
                    if (address->getArrSize().empty())
                        continue;
                    nodes.set(allocation->getId());
                    for (const SVFVar* size : address->getArrSize())
                    {
                        const auto* value = SVFUtil::dyn_cast<ValVar>(size);
                        const ICFGNode* def = value ? value->getICFGNode() : nullptr;
                        if (!def)
                            def = icfg->getGlobalICFGNode();
                        nodes.set(def->getId());
                        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(def))
                            nodes.set(call->getRetICFGNode()->getId());
                    }
                }
        return nodes;
    };
    const auto pointer = [&](const SVFVar* var)
    {
        if (!var || !SVFUtil::isa<ValVar>(var) || !var->isPointer())
            return;
        for (NodeID id : pta->getPts(var->getId()))
        {
            const BaseObjVar* base = svfir->getBaseObject(id);
            if (base && !base->isConstantByteSize())
                reads |= sizeReads(base);
        }
    };
    for (const SVFStmt* statement : node->getSVFStmts())
    {
        pointer(statement->getSrcNode());
        pointer(statement->getDstNode());
    }
    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
        for (const SVFVar* argument : call->getActualParms())
            pointer(argument);
}

bool AbstractInterpretation::preIndirectOn()
{
    static const bool on = []
    {
        const char* value = std::getenv("AE_PRE_INDIRECT");
        return value && value[0] == '1';
    }();
    return on;
}

bool AbstractInterpretation::schedCfgOn()
{
    static const bool on = []
    {
        const char* value = std::getenv("AE_SCHED_CFG");
        return value && value[0] == '1' && RelationalOptions::DepOrder();
    }();
    return on;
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
    if (act::handledBy.size() < slots)
        act::handledBy.resize(slots, 0);
    if (act::lastRun.size() < slots)
        act::lastRun.resize(slots, 0);
    if (act::lastRunEmpty.size() < slots)
        act::lastRunEmpty.resize(slots, 0);
    abstractTrace_.reserveNodes(slots);
    definedValues_.reserveNodes(slots);
    componentMemo_.lastContexts.reserveNodes(slots);
    allAnalyzedNodes.reserveNodes(slots);
}

void AbstractInterpretation::preparePreSchedule()
{
    const auto start = std::chrono::steady_clock::now();
    if (const char* check = std::getenv("AE_PRE_ACCESS_CHECK"))
    {
        pre::accessOn = true;
        accessEnclosingStrict = std::string(check) == "enclosing";
        accessCount = std::string(check) == "count" || accessEnclosingStrict;
        accessIcfg = icfg;
    }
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
    // Decision B's must-written tables of recursive functions, so reads take no lock (Reviewer DAG-AUDIT §4).
    precomputeRecursiveMustWritten();
    const auto& funcToWTO = preAnalysis->getFuncToWTO();
    preparePreCycles();
    wpoPrepare();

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
            // D-076: a capped call never runs its callees, in any context; its sets are its own (it writes its
            // return site, which the call node's sets already hold).
            if (recTopCall(call))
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

    // AE_WPO_CHECK (print-only, Boss #7760/#7764): condition W5 of a weak partial order over each function's WTO.
    // A declared read of node u by node v, both in loops of the same function, with u after v in the WTO's order,
    // satisfies W5 only if v heads a loop containing u. Counted by kind; a call's read of its own return site is the
    // storage its copy joins into and is skipped. AE_WPO_CHECK=exit stops after the count.
    if (const char* wpoCheck = std::getenv("AE_WPO_CHECK"))
    {
        enum { Control, Phi, Scalar, Route, Other, ControlOperand, EdgeCondition, Kinds };
        const char* kindName[Kinds] = {"control", "phi", "scalar", "route", "other", "control_operand",
                                       "edge_condition"};
        std::uint64_t backward[Kinds] = {}, intoHead = 0, reads = 0, loops = 0, controlSameAsHead = 0,
                      irreducibleLoops = 0, printed = 0, phiSnapshot = 0;
        const std::uint64_t printLimit = std::getenv("AE_WPO_CHECK_PRINT")
                                         ? std::strtoull(std::getenv("AE_WPO_CHECK_PRINT"), nullptr, 10) : 20;
        std::vector<std::pair<NodeID, const FunObjVar*>> funOrder;
        for (const auto& [fun, wto] : funcToWTO)
            funOrder.emplace_back(icfg->getFunEntryICFGNode(fun)->getId(), fun);
        std::sort(funOrder.begin(), funOrder.end());
        std::uint64_t recursiveSkipped = 0;
        for (const auto& [entryId, fun] : funOrder)
        {
            const ICFGWTO* wto = funcToWTO.at(fun);
            // D-076: functions in recursive call cycles are never analysed (their calls are capped).
            bool recursive = wto->scc.size() != 1;
            for (const FunObjVar* member : wto->scc)
                recursive |= isRecursiveFun(member);
            if (recursive)
            {
                ++recursiveSkipped;
                continue;
            }
            std::unordered_map<const ICFGNode*, std::uint32_t> pos;
            std::unordered_map<const ICFGNode*, std::vector<const ICFGCycleWTO*>> chain; // enclosing loops
            std::unordered_map<const ICFGNode*, const ICFGCycleWTO*> headOf;
            std::vector<const ICFGNode*> linear;
            std::vector<const ICFGCycleWTO*> stack;
            std::function<void(const ICFGWTOComp*)> walk = [&](const ICFGWTOComp* comp)
            {
                if (const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp))
                {
                    const ICFGNode* node = single->getICFGNode();
                    pos.emplace(node, static_cast<std::uint32_t>(linear.size()));
                    linear.push_back(node);
                    chain[node] = stack;
                    return;
                }
                const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(comp);
                ++loops;
                stack.push_back(cycle);
                const ICFGNode* head = cycle->head()->getICFGNode();
                pos.emplace(head, static_cast<std::uint32_t>(linear.size()));
                linear.push_back(head);
                chain[head] = stack;
                headOf[head] = cycle;
                // A loop is entered only through its head if no member other than the head has a predecessor
                // outside the loop (the members are those walked below).
                for (const ICFGWTOComp* child : cycle->getWTOComponents())
                    walk(child);
                stack.pop_back();
            };
            for (const ICFGWTOComp* comp : wto->getWTOComponents())
                walk(comp);
            for (const auto& [head, cycle] : headOf)
            {
                bool sideEntry = false;
                for (const auto& [node, loopsOf] : chain)
                {
                    if (node == head || std::find(loopsOf.begin(), loopsOf.end(), cycle) == loopsOf.end())
                        continue;
                    for (const ICFGEdge* edge : node->getInEdges())
                    {
                        const auto from = chain.find(edge->getSrcNode());
                        if (SVFUtil::isa<IntraCFGEdge>(edge) && from != chain.end() &&
                                std::find(from->second.begin(), from->second.end(), cycle) == from->second.end())
                            sideEntry = true;
                    }
                }
                irreducibleLoops += sideEntry;
            }
            const ICFGNode* funEntry = icfg->getFunEntryICFGNode(fun);
            for (const ICFGNode* v : linear)
            {
                const auto& vLoops = chain[v];
                if (vLoops.empty())
                    continue;
                const std::uint32_t pv = pos.at(v);
                for (NodeID k : nodeSets[v].reads)
                {
                    if (k >= keyOffset || k == v->getId() || !icfg->hasICFGNode(k))
                        continue;
                    const ICFGNode* u = icfg->getICFGNode(k);
                    const auto pu = pos.find(u);
                    if (pu == pos.end())
                        continue;
                    ++reads;
                    if (pu->second <= pv)
                        continue;
                    if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(v); call && call->getRetICFGNode() == u)
                        continue;
                    const auto& uLoops = chain[u];
                    if (const auto h = headOf.find(v); h != headOf.end() &&
                            std::find(uLoops.begin(), uLoops.end(), h->second) != uLoops.end())
                    {
                        ++intoHead;
                        continue;
                    }
                    int kind = Other;
                    if (depControlled(v))
                    {
                        const ICFGNode* first = depCtl_->entryOf(v);
                        if (first == u)
                            kind = Control;
                        else if (const DepControl::Parents* parents = first ? nullptr : depCtl_->parents(v))
                        {
                            if (parents->fromEntry && u == funEntry)
                                kind = Control;
                            for (const IntraCFGEdge* edge : parents->edges)
                                if (edge->getSrcNode() == u)
                                    kind = Control;
                        }
                    }
                    bool phi = false;
                    for (const SVFStmt* statement : v->getSVFStmts())
                        if (const auto* p = SVFUtil::dyn_cast<PhiStmt>(statement))
                        {
                            phi = true;
                            for (u32_t i = 0; i < p->getOpVarNum(); ++i)
                                if (p->getOpICFGNode(i) == u && kind == Other)
                                    kind = Phi;
                        }
                    if (kind == Other)
                        if (const int why = preReadKind(v, u))
                            kind = why == 2 && phi ? Phi : why;
                    // AE_WPO_A (a): a phi's read of a value defined later in its loop is a loop-carried scalar; the
                    // head's snapshot gathers, widens and scatters it, and the phi reads it before its definition
                    // runs again in the pass (the DAG's write-after-read edge). Listed apart, not a violation.
                    if (kind == Phi && wpoA())
                    {
                        ++phiSnapshot;
                        continue;
                    }
                    ++backward[kind];
                    // Innermost loop holding both: is v's block control-equivalent to its head (same CD parents)?
                    const ICFGCycleWTO* common = nullptr;
                    for (std::size_t i = 0; i < vLoops.size() && i < uLoops.size() && vLoops[i] == uLoops[i]; ++i)
                        common = vLoops[i];
                    bool sameAsHead = false;
                    if (kind == Control && common)
                    {
                        const ICFGNode* head = common->head()->getICFGNode();
                        const ICFGNode* vFirst = depCtl_->entryOf(v) ? depCtl_->entryOf(v) : v;
                        const ICFGNode* hFirst = depCtl_->entryOf(head) ? depCtl_->entryOf(head) : head;
                        const DepControl::Parents* a = depCtl_->parents(vFirst);
                        const DepControl::Parents* b = depCtl_->parents(hFirst);
                        if (a && b && a->fromEntry == b->fromEntry)
                        {
                            std::vector<const IntraCFGEdge*> x = a->edges, y = b->edges;
                            const auto byIds = [](const IntraCFGEdge* l, const IntraCFGEdge* r)
                            {
                                return std::make_pair(l->getSrcID(), l->getDstID()) <
                                       std::make_pair(r->getSrcID(), r->getDstID());
                            };
                            std::sort(x.begin(), x.end(), byIds);
                            std::sort(y.begin(), y.end(), byIds);
                            sameAsHead = x == y;
                        }
                        controlSameAsHead += sameAsHead;
                    }
                    if (printed++ < printLimit)
                        SVFUtil::errs() << "AE_WPO_CHECK back fun=" << fun->getName() << " kind=" << kindName[kind]
                                        << " reader=" << v->getId() << " source=" << u->getId() << " head="
                                        << (common ? (int)common->head()->getICFGNode()->getId() : -1)
                                        << (kind == Control ? (sameAsHead ? " cd_same_as_head" : " cd_differs") : "")
                                        << " | " << v->toString().substr(0, 70) << " <- "
                                        << u->toString().substr(0, 70) << '\n';
                }
            }
        }
        std::uint64_t total = 0;
        for (std::uint64_t n : backward)
            total += n;
        SVFUtil::errs() << "AE_WPO_CHECK recursive_funs_skipped=" << recursiveSkipped << " loops=" << loops
                        << " side_entry_loops=" << irreducibleLoops
                        << " reads_in_loops=" << reads << " backward_into_head=" << intoHead
                        << " w5_violations=" << total << " phi_via_snapshot=" << phiSnapshot;
        for (int kind = 0; kind < Kinds; ++kind)
            SVFUtil::errs() << ' ' << kindName[kind] << '=' << backward[kind];
        SVFUtil::errs() << " control_same_as_head=" << controlSameAsHead << '\n';
        if (std::string(wpoCheck) == "exit")
            std::exit(0);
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

    // Parallel C step 3: under overlays (AE_OVL, AE_ENTRY_CALLER) a callee
    // activation keeps its nodes, and those of every overlay function it
    // activates, in per-activation frames; the caller sees them only through
    // the call's record, read at the return site, which reads the call node.
    // A call to an overlay callee then names the callee closure without the
    // nodes of the overlay functions it reaches: what remains are shared
    // slots (roots, recursive functions, which order the tasks that reach
    // them), the caller chain, and the field-set keys (the PAG is shared).
    // AE_PRE_OVL_CLOSURE=1 keeps whole closures (A/B).
    Map<const FunObjVar*, Sets> ovlTrimmed;
    std::uint64_t trimmedNodes = 0;
    // AE_PRE_COMMON (diagnostic; D-073 table b): the functions without per-activation frames (roots, recursive
    // functions) that call sets reach, and how many components of one list write their nodes.
    static const bool commonOn = std::getenv("AE_PRE_COMMON") != nullptr;
    struct CommonRow
    {
        const FunObjVar* fun = nullptr;
        bool root = false, recursive = false;
        std::uint64_t nodes = 0, sitesOutside = 0, sitesInside = 0, fanIn = 0;
        std::uint64_t writerComps = 0, lists2 = 0, serial = 0, readerComps = 0;
    };
    std::vector<CommonRow> commonRows;
    std::vector<std::int32_t> commonOf;
    if (std::getenv("AE_OVL") && entryCallerOnly() && !std::getenv("AE_PRE_OVL_CLOSURE"))
    {
        Set<const FunObjVar*> roots;
        for (FIFOWorkList<const FunObjVar*> entries = collectProgEntryFuns(); !entries.empty();)
            roots.insert(entries.pop());
        const auto overlay = [&](const FunObjVar* f) { return !roots.count(f) && !isRecursiveFun(f); };
        // Overlay entries under C: their sets without call-site reads.
        Map<const ICFGNode*, Sets> entrySets;
        preEntryCallerSets_ = true;
        for (const auto& [fun, nodes] : funNodes)
        {
            if (!overlay(fun))
                continue;
            const ICFGNode* entry = icfg->getFunEntryICFGNode(fun);
            Sets& sets = entrySets[entry];
            preNodeSets(entry, sets.reads, sets.writes);
            for (NodeID key : nodeSets[entry].reads)
                if (key >= keyOffset)
                    sets.reads.set(key);
            sets.adds = nodeSets[entry].adds;
        }
        preEntryCallerSets_ = false;
        // An overlay function's trimmed sets: the union of the local sets (overlay entries without call-site reads)
        // of every function it reaches through `callees`, itself included, minus the nodes of the overlay functions
        // among them. localSets adds one function's part of both unions.
        const auto localSets = [&](const FunObjVar* f, Sets& sets, NodeBS& inside, NodeBS& shared)
        {
            for (const ICFGNode* node : funNodes.at(f))
            {
                if (overlay(f))
                    inside.set(node->getId());
                else
                    shared.set(node->getId());
                const auto c = entrySets.find(node);
                const Sets& own = c != entrySets.end() ? c->second : nodeSets[node];
                sets.reads |= own.reads;
                sets.writes |= own.writes;
                sets.adds |= own.adds;
            }
        };
        // Reference: one walk per overlay function over the functions it reaches (quadratic in program size).
        const auto trimByWalk = [&](Map<const FunObjVar*, Sets>& out, Map<const FunObjVar*, NodeBS>& sharedOut)
        {
            for (const auto& [fun, nodes] : funNodes)
            {
                if (!overlay(fun))
                    continue;
                Set<const FunObjVar*> seen{fun};
                std::vector<const FunObjVar*> work{fun};
                NodeBS inside;
                NodeBS& shared = sharedOut[fun];
                Sets& trimmed = out[fun];
                while (!work.empty())
                {
                    const FunObjVar* f = work.back();
                    work.pop_back();
                    const auto fn = funNodes.find(f);
                    if (fn == funNodes.end())
                        continue;
                    localSets(f, trimmed, inside, shared);
                    for (const ICFGNode* node : fn->second)
                        if (const auto t = callees.find(node); t != callees.end())
                            for (const FunObjVar* callee : t->second)
                                if (seen.insert(callee).second)
                                    work.push_back(callee);
                }
                trimmed.reads.intersectWithComplement(inside);
                trimmed.writes.intersectWithComplement(inside);
            }
        };
        // Boss #5218 step 1: both unions are reachability closures over `callees`, so one pass over its strongly
        // connected components in reverse topological order (Tarjan's order) computes them for every function. A
        // component's union is its members' local sets plus the unions of the components its members call, all of
        // which Tarjan finishes first. Callees without nodes contribute nothing, as in the walk. Same sets by
        // construction; AE_PRE_TRIM_CHECK=1 compares them with the walk's and aborts on any difference, and
        // AE_PRE_TRIM_OLD=1 uses the walk.
        const auto trimBySccs = [&](Map<const FunObjVar*, Sets>& out, Map<const FunObjVar*, NodeBS>& sharedOut)
        {
            std::unordered_map<const FunObjVar*, std::vector<const FunObjVar*>> succ;
            for (const auto& [fun, nodes] : funNodes)
            {
                std::vector<const FunObjVar*>& next = succ[fun];
                for (const ICFGNode* node : nodes)
                    if (const auto t = callees.find(node); t != callees.end())
                        for (const FunObjVar* callee : t->second)
                            if (funNodes.count(callee))
                                next.push_back(callee);
            }
            struct Component
            {
                Sets sets;
                NodeBS inside;
                NodeBS shared; // nodes of the roots and recursive functions the component reaches
            };
            std::vector<Component> comps;
            std::unordered_map<const FunObjVar*, std::size_t> compOf;
            std::unordered_map<const FunObjVar*, std::pair<unsigned, unsigned>> order; // index, lowlink
            std::vector<const FunObjVar*> stack;
            Set<const FunObjVar*> onStack;
            unsigned counter = 0;
            struct Frame
            {
                const FunObjVar* fun;
                std::size_t next;
            };
            const auto open = [&](const FunObjVar* f, std::vector<Frame>& frames)
            {
                order[f] = {counter, counter};
                ++counter;
                stack.push_back(f);
                onStack.insert(f);
                frames.push_back({f, 0});
            };
            for (const auto& [root, rootNodes] : funNodes)
            {
                if (order.count(root))
                    continue;
                std::vector<Frame> frames;
                open(root, frames);
                while (!frames.empty())
                {
                    const FunObjVar* v = frames.back().fun;
                    const std::vector<const FunObjVar*>& next = succ.at(v);
                    if (frames.back().next < next.size())
                    {
                        const FunObjVar* w = next[frames.back().next++];
                        const auto seen = order.find(w);
                        if (seen == order.end())
                            open(w, frames);
                        else if (onStack.count(w))
                            order[v].second = std::min(order[v].second, seen->second.first);
                        continue;
                    }
                    frames.pop_back();
                    const auto [index, low] = order.at(v);
                    if (!frames.empty())
                    {
                        unsigned& parentLow = order[frames.back().fun].second;
                        parentLow = std::min(parentLow, low);
                    }
                    if (low != index)
                        continue;
                    const std::size_t id = comps.size();
                    std::vector<const FunObjVar*> members;
                    for (const FunObjVar* w = nullptr; w != v;)
                    {
                        w = stack.back();
                        stack.pop_back();
                        onStack.erase(w);
                        compOf[w] = id;
                        members.push_back(w);
                    }
                    Component comp;
                    for (const FunObjVar* m : members)
                    {
                        localSets(m, comp.sets, comp.inside, comp.shared);
                        for (const FunObjVar* callee : succ.at(m))
                        {
                            const std::size_t other = compOf.at(callee);
                            if (other == id)
                                continue;
                            comp.sets.reads |= comps[other].sets.reads;
                            comp.sets.writes |= comps[other].sets.writes;
                            comp.sets.adds |= comps[other].sets.adds;
                            comp.inside |= comps[other].inside;
                            comp.shared |= comps[other].shared;
                        }
                    }
                    comps.push_back(std::move(comp));
                }
            }
            for (const auto& [fun, nodes] : funNodes)
            {
                if (!overlay(fun))
                    continue;
                const Component& comp = comps[compOf.at(fun)];
                sharedOut[fun] = comp.shared;
                Sets& trimmed = out[fun];
                trimmed = comp.sets;
                trimmed.reads.intersectWithComplement(comp.inside);
                trimmed.writes.intersectWithComplement(comp.inside);
            }
        };
        static const bool trimOld = std::getenv("AE_PRE_TRIM_OLD") != nullptr;
        static const bool trimCheck = std::getenv("AE_PRE_TRIM_CHECK") != nullptr;
        Map<const FunObjVar*, NodeBS> ovlShared;
        if (trimOld)
            trimByWalk(ovlTrimmed, ovlShared);
        else
            trimBySccs(ovlTrimmed, ovlShared);
        if (trimCheck)
        {
            Map<const FunObjVar*, Sets> other;
            Map<const FunObjVar*, NodeBS> otherShared;
            if (trimOld)
                trimBySccs(other, otherShared);
            else
                trimByWalk(other, otherShared);
            std::size_t differ = 0;
            for (const auto& [fun, sets] : ovlTrimmed)
            {
                const auto o = other.find(fun);
                if (o != other.end() && o->second.reads == sets.reads && o->second.writes == sets.writes &&
                        o->second.adds == sets.adds)
                    continue;
                if (++differ <= 5)
                    std::fprintf(stderr, "AE_PRE_TRIM_CHECK differ %s\n", fun->getName().c_str());
            }
            std::fprintf(stderr, "AE_PRE_TRIM_CHECK funs=%zu other=%zu differ=%zu\n", ovlTrimmed.size(),
                         other.size(), differ);
            if (differ || other.size() != ovlTrimmed.size())
                std::abort();
        }
        // D-073 step A (Boss #6669): under -ae-dep-order a call to an overlay callee is ordered by SSA. The call
        // node's own sets already hold its memory-SSA mu on both graphs (content and meta route inputs), the actual
        // parameters' defs, the return site and the CD parents; preEntrySiteReads adds the activating site's entry
        // reads. Of the callee's trimmed closure only the shared-slot part stays (nodes of the roots and recursive
        // functions it reaches, until step B gives them per-context frames) and the field-set keys; the closure's
        // reads of other overlay functions' nodes (the caller chain, held in private frames) are dropped; nodes of roots
        // and recursive functions and the global node stay. AE_PRE_CALL_SSA=0 keeps everything.
        static const bool callSsa = []
        {
            const char* e = std::getenv("AE_PRE_CALL_SSA");
            return !e || std::string(e) != "0";
        }();
        if (RelationalOptions::DepOrder() && callSsa)
        {
            // Only caller-chain nodes of overlay functions are dropped (private frames). other_*: kept nodes of roots
            // and recursive functions outside the reach walk (Reviewer #6687). A dropped write aborts.
            std::uint64_t droppedReads = 0, droppedWrites = 0, overlayReads = 0, overlayWrites = 0, otherReads = 0,
                          otherWrites = 0;
            const auto keep = [&](NodeBS& keys, const NodeBS& shared, bool write)
            {
                NodeBS kept;
                for (NodeID key : keys)
                {
                    const ICFGNode* n = key < keyOffset ? icfg->getICFGNode(key) : nullptr;
                    const FunObjVar* f = n ? n->getFun() : nullptr;
                    // Nodes of roots and recursive functions (shared slots) stay even outside the reach walk: the
                    // memo's scalar-input collection reads, e.g., a root entry's values from inside the callee.
                    if (key >= keyOffset || shared.test(key) || !f || !overlay(f))
                    {
                        if (!shared.test(key) && key < keyOffset)
                            ++(write ? otherWrites : otherReads);
                        kept.set(key);
                        continue;
                    }
                    ++(write ? droppedWrites : droppedReads);
                    ++(write ? overlayWrites : overlayReads);
                }
                keys = std::move(kept);
            };
            for (auto& [fun, trimmed] : ovlTrimmed)
            {
                const NodeBS& shared = ovlShared[fun];
                keep(trimmed.reads, shared, false);
                keep(trimmed.writes, shared, true);
            }
            std::fprintf(stderr, "AE_PRE_CALL_SSA funs=%zu dropped_reads=%llu dropped_writes=%llu overlay_reads=%llu "
                         "overlay_writes=%llu other_reads=%llu other_writes=%llu\n", ovlTrimmed.size(),
                         (unsigned long long)droppedReads, (unsigned long long)droppedWrites,
                         (unsigned long long)overlayReads, (unsigned long long)overlayWrites,
                         (unsigned long long)otherReads, (unsigned long long)otherWrites);
            if (droppedWrites)
            {
                std::fprintf(stderr, "AE_PRE_CALL_SSA: a call set would drop %llu writes\n",
                             (unsigned long long)droppedWrites);
                std::abort();
            }
        }
        for (const auto& [fun, trimmed] : ovlTrimmed)
        {
            trimmedNodes += closure[fun].writes.count();
            trimmedNodes -= trimmed.writes.count();
        }
        if (commonOn)
        {
            commonOf.assign(keyOffset, -1);
            std::vector<std::pair<NodeID, const FunObjVar*>> order;
            for (const auto& [fun, nodes] : funNodes)
                if (!overlay(fun) && !nodes.empty())
                    order.push_back({icfg->getFunEntryICFGNode(fun)->getId(), fun});
            std::sort(order.begin(), order.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
            for (const auto& [entry, fun] : order)
            {
                const auto index = static_cast<std::int32_t>(commonRows.size());
                CommonRow row;
                row.fun = fun;
                row.root = roots.count(fun) != 0;
                row.recursive = isRecursiveFun(fun);
                for (const ICFGNode* node : funNodes.at(fun))
                    if (node->getId() < keyOffset)
                    {
                        commonOf[node->getId()] = index;
                        ++row.nodes;
                    }
                commonRows.push_back(row);
            }
            for (const auto& [call, targets] : callees)
                for (const FunObjVar* callee : targets)
                {
                    const NodeID entry = icfg->getFunEntryICFGNode(callee)->getId();
                    const std::int32_t g = entry < commonOf.size() ? commonOf[entry] : -1;
                    if (g < 0)
                        continue;
                    const bool inside = preAnalysis->getPointerAnalysis()->inSameCallGraphSCC(call->getFun(), callee);
                    ++(inside ? commonRows[g].sitesInside : commonRows[g].sitesOutside);
                }
            for (const auto& [fun, shared] : ovlShared)
            {
                std::vector<bool> seen(commonRows.size(), false);
                for (NodeID key : shared)
                    if (key < commonOf.size() && commonOf[key] >= 0 && !seen[commonOf[key]])
                    {
                        seen[commonOf[key]] = true;
                        ++commonRows[commonOf[key]].fanIn;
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
    // Per-key scratch of conflictPreds, indexed by key and reused across lists (the hash maps and vectors rebuilt
    // for every list were about 60% of the schedule build on i40e). A slot is live in the current call only if its
    // stamp equals `epoch`; otherwise it reads as absent/empty, exactly like a fresh map.
    struct ConflictScratch
    {
        std::uint32_t epoch = 0;
        std::vector<std::uint32_t> writerStamp, lastWriter;
        std::vector<std::uint32_t> readerStamp, adderStamp, keyReaderStamp;
        std::vector<std::vector<std::uint32_t>> readers, keyAdders, keyReaders;
        std::vector<std::uint32_t> mark;
        void fit(NodeID key)
        {
            if (key < writerStamp.size())
                return;
            const std::size_t size = std::max<std::size_t>(key + 1, writerStamp.size() * 2);
            writerStamp.resize(size, 0);
            lastWriter.resize(size);
            readerStamp.resize(size, 0);
            adderStamp.resize(size, 0);
            keyReaderStamp.resize(size, 0);
            readers.resize(size);
            keyAdders.resize(size);
            keyReaders.resize(size);
        }
        // The list of `key` in `lists`, emptied first if it is stale.
        std::vector<std::uint32_t>& list(std::vector<std::vector<std::uint32_t>>& lists,
                                         std::vector<std::uint32_t>& stamps, NodeID key)
        {
            if (stamps[key] != epoch)
            {
                stamps[key] = epoch;
                lists[key].clear();
            }
            return lists[key];
        }
        const std::vector<std::uint32_t>* find(const std::vector<std::vector<std::uint32_t>>& lists,
                                               const std::vector<std::uint32_t>& stamps, NodeID key) const
        {
            return key < stamps.size() && stamps[key] == epoch ? &lists[key] : nullptr;
        }
    } scratch;
    const auto conflictPreds = [&scratch](const std::vector<Sets>& all)
    {
        const std::uint32_t n = static_cast<std::uint32_t>(all.size());
        std::vector<std::vector<std::uint32_t>> preds(n);
        ConflictScratch& s = scratch;
        ++s.epoch;
        // Field-set keys: every walk follows every earlier creation of its
        // key and every creation follows every earlier walk.
        s.mark.assign(n, UINT32_MAX);
        for (std::uint32_t j = 0; j < n; ++j)
        {
            const auto depend = [&](std::uint32_t i)
            {
                if (i != j && s.mark[i] != j)
                {
                    s.mark[i] = j;
                    preds[j].push_back(i);
                }
            };
            const auto writer = [&](NodeID key)
            {
                if (key < s.writerStamp.size() && s.writerStamp[key] == s.epoch)
                    depend(s.lastWriter[key]);
            };
            for (NodeID key : all[j].reads)
            {
                if (key >= keyOffset)
                {
                    if (const auto* a = s.find(s.keyAdders, s.adderStamp, key))
                        for (std::uint32_t i : *a)
                            depend(i);
                    continue;
                }
                writer(key);
            }
            for (NodeID key : all[j].adds)
                if (const auto* r = s.find(s.keyReaders, s.keyReaderStamp, key))
                    for (std::uint32_t i : *r)
                        depend(i);
            for (NodeID key : all[j].writes)
            {
                writer(key);
                if (const auto* r = s.find(s.readers, s.readerStamp, key))
                    for (std::uint32_t i : *r)
                        depend(i);
            }
            for (NodeID key : all[j].writes)
            {
                s.fit(key);
                s.writerStamp[key] = s.epoch;
                s.lastWriter[key] = j;
                s.list(s.readers, s.readerStamp, key).clear();
            }
            for (NodeID key : all[j].reads)
            {
                if (key >= keyOffset)
                {
                    s.fit(key);
                    s.list(s.keyReaders, s.keyReaderStamp, key).push_back(j);
                }
                else if (!all[j].writes.test(key))
                {
                    s.fit(key);
                    s.list(s.readers, s.readerStamp, key).push_back(j);
                }
            }
            for (NodeID key : all[j].adds)
            {
                s.fit(key);
                s.list(s.keyAdders, s.adderStamp, key).push_back(j);
            }
        }
        return preds;
    };

    // One node's part of a component's sets: its own sets and, at a call, those of every callee (an overlay
    // callee's trimmed sets plus this site's entry reads, else the callee's whole closure).
    const auto addNodeSets = [&](const ICFGNode* node, Sets& sets)
    {
        const Sets& own = nodeSets[node];
        sets.reads |= own.reads;
        sets.writes |= own.writes;
        sets.adds |= own.adds;
        const auto targets = callees.find(node);
        if (targets == callees.end())
            return;
        for (const FunObjVar* callee : targets->second)
        {
            const Sets* other = nullptr;
            if (const auto trimmed = ovlTrimmed.find(callee); trimmed != ovlTrimmed.end())
            {
                other = &trimmed->second;
                preEntrySiteReads(icfg->getFunEntryICFGNode(callee), node, sets.reads);
            }
            else if (const auto whole = closure.find(callee); whole != closure.end())
                other = &whole->second;
            if (!other)
                continue;
            sets.reads |= other->reads;
            sets.writes |= other->writes;
            sets.adds |= other->adds;
        }
    };

    std::uint64_t lists = 0, components = 0, edges = 0, depth = 0;
    // AE_SCHED_CFG (Boss #7906): ICFG-predecessor edges added to the lists' DAGs. An ICFG edge that runs against the
    // list's order is counted and skipped: the five paper programs have none; 21 of the 128 regress cases whose
    // dependence-order lists differ from the ICFG WTO have some.
    std::uint64_t cfgAdded = 0, cfgBackward = 0;
    const auto addCfgPreds = [&](const std::vector<const ICFGWTOComp*>& comps,
                                 std::vector<std::vector<std::uint32_t>>& preds)
    {
        const std::uint32_t n = static_cast<std::uint32_t>(comps.size());
        std::unordered_map<NodeID, std::uint32_t> where;
        std::vector<std::vector<const ICFGNode*>> nodes(n);
        for (std::uint32_t j = 0; j < n; ++j)
        {
            std::vector<const ICFGWTOComp*> stack{comps[j]};
            while (!stack.empty())
            {
                const ICFGWTOComp* c = stack.back();
                stack.pop_back();
                if (const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(c))
                {
                    nodes[j].push_back(single->getICFGNode());
                    continue;
                }
                const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(c);
                nodes[j].push_back(cycle->head()->getICFGNode());
                for (const ICFGWTOComp* inner : cycle->getWTOComponents())
                    stack.push_back(inner);
            }
            for (const ICFGNode* node : nodes[j])
                where.emplace(node->getId(), j);
        }
        std::vector<std::uint32_t> mark(n, UINT32_MAX);
        for (std::uint32_t j = 0; j < n; ++j)
        {
            for (std::uint32_t i : preds[j])
                mark[i] = j;
            const auto addFrom = [&](const ICFGNode* src)
            {
                const auto found = where.find(src->getId());
                if (found == where.end() || found->second == j)
                    return;
                const std::uint32_t i = found->second;
                if (i > j)
                {
                    ++cfgBackward;
                    return;
                }
                if (mark[i] == j)
                    return;
                mark[i] = j;
                preds[j].push_back(i);
                ++cfgAdded;
            };
            for (const ICFGNode* node : nodes[j])
            {
                for (const ICFGEdge* edge : node->getInEdges())
                    addFrom(edge->getSrcNode());
                // A return node's control-flow predecessor is its call node wherever the WTO steps from the call to
                // its return node (ICFGWTO::getSuccessors): a target outside the caller's call-graph SCC. The ICFG joins
                // the two by an edge only when the callee has no body.
                if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
                {
                    const CallICFGNode* call = ret->getCallICFGNode();
                    for (const ICFGEdge* out : call->getOutEdges())
                        if (!isRecursiveCallSite(call, out->getDstNode()->getFun()))
                        {
                            addFrom(call);
                            break;
                        }
                }
            }
        }
    };
    static const bool debug = std::getenv("AE_PRE_DEBUG") != nullptr;
    // v1.9 (Boss #5603/#5610): each list's component sets are built once, innermost cycle first. A cycle
    // component's sets are its head's part plus the union of its body components' sets, which are the sets of the
    // cycle's own list; finishList adds that union into `whole`. So each node's part (a call node's callee union and
    // entry-site reads included) is computed once, where v1.8 collected every nested node again for each enclosing
    // list (on i40e 367 times per node). Unions do not depend on order, so every set, edge and key is the same.
    // finishList builds one list's DAG from its component sets `all`, which are complete.
    const auto finishList = [&](const void* owner, const std::vector<const ICFGWTOComp*>& comps,
                                const std::vector<Sets>& all, Sets* whole)
    {
        const std::uint32_t n = static_cast<std::uint32_t>(comps.size());
        if (!commonRows.empty())
        {
            // Per shared function: components of this list that write (read) its nodes. Writers of one function in
            // one list are ordered among themselves (write-after-write), so writers - 1 is a lower bound of the
            // chain they force.
            std::vector<std::uint32_t> writers(commonRows.size(), 0), readers(commonRows.size(), 0);
            std::vector<std::int32_t> touched;
            std::vector<std::uint32_t> stamp(commonRows.size(), UINT32_MAX), rstamp(commonRows.size(), UINT32_MAX);
            for (std::uint32_t j = 0; j < n; ++j)
            {
                for (NodeID key : all[j].writes)
                {
                    const std::int32_t g = key < commonOf.size() ? commonOf[key] : -1;
                    if (g < 0 || stamp[g] == j)
                        continue;
                    stamp[g] = j;
                    if (writers[g]++ == 0 && readers[g] == 0)
                        touched.push_back(g);
                }
                for (NodeID key : all[j].reads)
                {
                    const std::int32_t g = key < commonOf.size() ? commonOf[key] : -1;
                    if (g < 0 || rstamp[g] == j)
                        continue;
                    rstamp[g] = j;
                    if (readers[g]++ == 0 && writers[g] == 0)
                        touched.push_back(g);
                }
            }
            for (std::int32_t g : touched)
            {
                CommonRow& row = commonRows[g];
                row.writerComps += writers[g];
                row.readerComps += readers[g];
                if (writers[g] >= 2)
                {
                    ++row.lists2;
                    row.serial += writers[g] - 1;
                }
            }
        }
        PreList& list = preLists_[owner];
        list.comps = comps;
        list.dag.n = n;
        list.dag.succ.assign(n, {});
        list.dag.indeg.assign(n, 0);
        auto preds = conflictPreds(all);
        if (schedCfgOn())
            addCfgPreds(comps, preds);
        list.keyReads.assign(n, {});
        list.keyAdds.assign(n, {});
        if (pre::accessOn)
        {
            list.reads.assign(n, {});
            list.writes.assign(n, {});
            for (std::uint32_t j = 0; j < n; ++j)
            {
                list.reads[j] = all[j].reads;
                list.writes[j] = all[j].writes;
            }
        }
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
                        const auto funName = [&](int id) -> std::string
                        {
                            if (id < 0 || (NodeID)id >= keyOffset)
                                return "-";
                            const ICFGNode* n = icfg->getICFGNode((NodeID)id);
                            return n && n->getFun() ? n->getFun()->getName() : "global";
                        };
                        std::fprintf(stderr, "AE_PRE_EDGE %u(%u) -> %u(%u) raw=%d(%u)@%s war=%d(%u)@%s waw=%d(%u)@%s key=%d(%u)\n",
                                     i, nodeOf(comps[i])->getId(), j, here->getId(),
                                     first(raw), raw.count(), funName(first(raw)).c_str(),
                                     first(war), war.count(), funName(first(war)).c_str(),
                                     first(waw), waw.count(), funName(first(waw)).c_str(),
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
            // AE_PRE_KINDS (diagnostic, Boss #6618): every edge by the kind of its conflict, and whether every
            // conflicting node lies outside the list's own function (a call component's callee closure).
            static const bool kinds = std::getenv("AE_PRE_KINDS") != nullptr;
            if (kinds && !preds[j].empty())
            {
                const auto nodeOfK = [](const ICFGWTOComp* c)
                {
                    const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(c);
                    return single ? single->getICFGNode()
                           : SVFUtil::cast<ICFGCycleWTO>(c)->head()->getICFGNode();
                };
                const FunObjVar* own = nodeOfK(comps[j])->getFun();
                for (std::uint32_t i : preds[j])
                {
                    const Sets& before = all[i];
                    NodeBS raw = before.writes & all[j].reads;
                    NodeBS war = before.reads & all[j].writes;
                    NodeBS waw = before.writes & all[j].writes;
                    const NodeBS key = (before.adds & all[j].reads) | (before.reads & all[j].adds);
                    const auto plain = [&](NodeBS& bs)
                    {
                        NodeBS out;
                        for (NodeID id : bs)
                            if (id < keyOffset)
                                out.set(id);
                        bs = out;
                    };
                    plain(raw); plain(war); plain(waw);
                    ++pre::kindEdges;
                    if (!raw.empty()) ++pre::kindRaw;
                    if (!war.empty()) ++pre::kindWar;
                    if (!waw.empty()) ++pre::kindWaw;
                    if (!key.empty()) ++pre::kindKey;
                    if (raw.empty() && (!war.empty() || !waw.empty())) ++pre::kindStorageOnly;
                    if (raw.empty() && war.empty() && waw.empty()) ++pre::kindKeyOnly;
                    NodeBS any = raw;
                    any |= war;
                    any |= waw;
                    bool ownHit = false;
                    for (NodeID id : any)
                    {
                        const ICFGNode* n = icfg->getICFGNode(id);
                        if (n && n->getFun() == own)
                        {
                            ownHit = true;
                            break;
                        }
                    }
                    if (!any.empty() && !ownHit)
                    {
                        ++pre::kindClosureOnly;
                        if (!raw.empty()) ++pre::kindClosureRaw;
                    }
                    const auto* call = SVFUtil::dyn_cast<ICFGSingletonWTO>(comps[i]);
                    const auto* callJ = SVFUtil::dyn_cast<ICFGSingletonWTO>(comps[j]);
                    if ((call && SVFUtil::isa<CallICFGNode>(call->getICFGNode())) ||
                            (callJ && SVFUtil::isa<CallICFGNode>(callJ->getICFGNode())))
                        ++pre::kindCallEnd;
                    if (SVFUtil::isa<ICFGCycleWTO>(comps[i]) || SVFUtil::isa<ICFGCycleWTO>(comps[j]))
                        ++pre::kindLoopEnd;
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
            // AE_PRE_EXTRA (diagnostic): the real DAG's edges absent from the
            // c-v22 model, with the first conflicting node and its function.
            static const bool extra = std::getenv("AE_PRE_EXTRA") != nullptr;
            if (extra)
                for (std::uint32_t j = 0; j < n; ++j)
                    for (std::uint32_t i : preds[j])
                    {
                        if (std::find(combinedPreds[j].begin(), combinedPreds[j].end(), i) != combinedPreds[j].end())
                            continue;
                        const NodeBS raw = all[i].writes & all[j].reads;
                        const NodeBS war = all[i].reads & all[j].writes;
                        const NodeBS waw = all[i].writes & all[j].writes;
                        const NodeBS key = (all[i].adds & all[j].reads) | (all[i].reads & all[j].adds);
                        const auto describe = [&](const char* kind, const NodeBS& bs)
                        {
                            if (bs.empty())
                                return;
                            const NodeID id = *bs.begin();
                            std::string where = "key";
                            int nodeKind = -1;
                            if (id < keyOffset)
                            {
                                const ICFGNode* node = icfg->getICFGNode(id);
                                where = node && node->getFun() ? node->getFun()->getName() : "global";
                                nodeKind = node ? (int)node->getNodeKind() : -1;
                            }
                            const bool inLocal = local[i].writes.test(id) || local[j].writes.test(id);
                            std::fprintf(stderr, "AE_PRE_EXTRA %s n=%u node=%u fun=%s kind=%d local_write=%d\n",
                                         kind, bs.count(), id, where.c_str(), nodeKind, inLocal ? 1 : 0);
                        };
                        describe("raw", raw);
                        describe("war", war);
                        describe("waw", waw);
                        describe("key", key);
                    }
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
        if (whole)
            for (const Sets& sets : all)
            {
                whole->reads |= sets.reads;
                whole->writes |= sets.writes;
                whole->adds |= sets.adds;
            }
    };
    // Lists of one function, innermost first, with an explicit stack (WTO nesting can be deep). A frame's `whole`
    // points into its parent's `all`, whose buffer stays put while frames are pushed and popped.
    struct ListFrame
    {
        const void* owner;
        std::vector<const ICFGWTOComp*> comps;
        std::vector<Sets> all;
        std::size_t next;
        Sets* whole;
    };
    for (const auto& [fun, wto] : funcToWTO)
    {
        std::vector<ListFrame> frames;
        std::vector<const ICFGWTOComp*> top(wto->getWTOComponents().begin(), wto->getWTOComponents().end());
        const std::size_t topSize = top.size();
        frames.push_back({fun, std::move(top), std::vector<Sets>(topSize), 0, nullptr});
        while (!frames.empty())
        {
            ListFrame& frame = frames.back();
            if (frame.next < frame.comps.size())
            {
                const std::size_t j = frame.next++;
                if (const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(frame.comps[j]))
                {
                    addNodeSets(single->getICFGNode(), frame.all[j]);
                    continue;
                }
                const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(frame.comps[j]);
                addNodeSets(cycle->head()->getICFGNode(), frame.all[j]);
                Sets* const into = &frame.all[j];
                std::vector<const ICFGWTOComp*> body(cycle->getWTOComponents().begin(),
                                                     cycle->getWTOComponents().end());
                const std::size_t bodySize = body.size();
                frames.push_back({cycle, std::move(body), std::vector<Sets>(bodySize), 0, into}); // frame now dangles
                continue;
            }
            ListFrame done = std::move(frame);
            frames.pop_back();
            finishList(done.owner, done.comps, done.all, done.whole);
        }
    }
    // AE_PRE_INDIRECT (Boss #7697 item 1): one list per multi-target indirect call, keyed by the call node. Target
    // j's sets are its part of the call component's sets (addNodeSets' callee part: an overlay callee's trimmed sets
    // plus this site's entry reads, else its whole closure); conflicting targets keep handleFunCall's order. The
    // call node's own sets stay with the call component, which runs this list inside its task.
    if (preIndirectOn())
    {
        std::uint64_t indirectLists = 0, indirectTargets = 0, indirectEdges = 0, indirectSerial = 0;
        static const bool sortById = std::getenv("AE_DET_SORT_CALLEES") != nullptr;
        for (const auto& [node, found] : callees)
        {
            const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
            if (!call || call->getCalledFunction() || found.size() < 2)
                continue;
            std::vector<const FunObjVar*> order = found;
            if (sortById)
                std::sort(order.begin(), order.end(),
                          [](const FunObjVar* a, const FunObjVar* b) { return a->getId() < b->getId(); });
            const std::uint32_t n = static_cast<std::uint32_t>(order.size());
            std::vector<Sets> all(n);
            for (std::uint32_t j = 0; j < n; ++j)
            {
                const Sets* other = nullptr;
                if (const auto trimmed = ovlTrimmed.find(order[j]); trimmed != ovlTrimmed.end())
                {
                    other = &trimmed->second;
                    preEntrySiteReads(icfg->getFunEntryICFGNode(order[j]), node, all[j].reads);
                }
                else if (const auto whole = closure.find(order[j]); whole != closure.end())
                    other = &whole->second;
                if (!other)
                    continue;
                all[j].reads |= other->reads;
                all[j].writes |= other->writes;
                all[j].adds |= other->adds;
            }
            PreList& list = preLists_[call];
            list.targets = order;
            list.dag.n = n;
            list.dag.succ.assign(n, {});
            list.dag.indeg.assign(n, 0);
            list.dag.edges = 0;
            const auto preds = conflictPreds(all);
            for (std::uint32_t j = 0; j < n; ++j)
            {
                for (std::uint32_t i : preds[j])
                {
                    list.dag.succ[i].push_back(j);
                    ++list.dag.indeg[j];
                }
                list.dag.edges += preds[j].size();
            }
            list.keyReads.assign(n, {});
            list.keyAdds.assign(n, {});
            for (std::uint32_t j = 0; j < n; ++j)
            {
                for (NodeID key : all[j].reads)
                    if (key >= keyOffset)
                        list.keyReads[j].set(key);
                list.keyAdds[j] = all[j].adds;
            }
            if (pre::accessOn)
            {
                list.reads.assign(n, {});
                list.writes.assign(n, {});
                for (std::uint32_t j = 0; j < n; ++j)
                {
                    list.reads[j] = all[j].reads;
                    list.writes[j] = all[j].writes;
                }
            }
            std::vector<std::uint32_t> level(n, 1);
            std::uint32_t longest = 1;
            for (std::uint32_t i = 0; i < n; ++i)
                for (std::uint32_t j : list.dag.succ[i])
                {
                    level[j] = std::max(level[j], level[i] + 1);
                    longest = std::max(longest, level[j]);
                }
            ++indirectLists;
            indirectTargets += n;
            indirectEdges += list.dag.edges;
            indirectSerial += longest == n;
            if (std::getenv("AE_PRE_INDIRECT_LIST"))
                std::fprintf(stderr, "AE_PRE_INDIRECT_LIST call=%u fun=%s targets=%u edges=%llu longest=%u\n",
                             call->getId(), call->getFun()->getName().c_str(), n,
                             (unsigned long long)list.dag.edges, longest);
        }
        std::fprintf(stderr, "AE_PRE_INDIRECT lists=%llu targets=%llu edges=%llu fully_serial=%llu\n",
                     (unsigned long long)indirectLists, (unsigned long long)indirectTargets,
                     (unsigned long long)indirectEdges, (unsigned long long)indirectSerial);
    }
    const double seconds =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    // AE_PRE_DAG_DUMP=<file> (print-only, Theorem P check, Boss #7758): every list's components, named by node id
    // (a cycle by its head), and its DAG edges, so the precedence of two orders can be compared offline.
    if (const char* dumpPath = std::getenv("AE_PRE_DAG_DUMP"))
        if (std::FILE* out = std::fopen(dumpPath, "w"))
        {
            for (const auto& [owner, list] : preLists_)
            {
                (void)owner;
                // An indirect-call list holds one task per target and no components (AE_PRE_INDIRECT).
                if (list.comps.size() != list.dag.n)
                {
                    std::fprintf(out, "T %u", list.dag.n);
                    for (const FunObjVar* f : list.targets)
                        std::fprintf(out, " %s", f->getName().c_str());
                    std::fprintf(out, "\n");
                    for (std::uint32_t i = 0; i < list.dag.n; ++i)
                        for (std::uint32_t j : list.dag.succ[i])
                            std::fprintf(out, "E %u %u\n", i, j);
                    continue;
                }
                std::fprintf(out, "L %u", list.dag.n);
                for (std::uint32_t i = 0; i < list.dag.n; ++i)
                {
                    const ICFGWTOComp* c = list.comps[i];
                    const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(c);
                    std::fprintf(out, " %s%u", single ? "" : "c",
                                 single ? single->getICFGNode()->getId()
                                        : SVFUtil::cast<ICFGCycleWTO>(c)->head()->getICFGNode()->getId());
                }
                std::fprintf(out, "\n");
                for (std::uint32_t i = 0; i < list.dag.n; ++i)
                    for (std::uint32_t j : list.dag.succ[i])
                        std::fprintf(out, "E %u %u\n", i, j);
            }
            std::fclose(out);
        }
    // AE_PRE_SCHEDULE_HASH=1 (Boss #5610): one hash over every list's components, DAG edges, in-degrees and
    // field-set keys, the schedule the runtime reads. Lists are summed, so the order they were built in does not
    // matter; a list is named by its components' node ids.
    if (std::getenv("AE_PRE_SCHEDULE_HASH"))
    {
        const auto nodeOf = [](const ICFGWTOComp* c) -> NodeID
        {
            if (const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(c))
                return single->getICFGNode()->getId();
            return SVFUtil::cast<ICFGCycleWTO>(c)->head()->getICFGNode()->getId();
        };
        std::uint64_t total = 0;
        for (const auto& [owner, list] : preLists_)
        {
            (void)owner;
            std::uint64_t h = census::mix(0x9e3779b97f4a7c15ULL, list.dag.n);
            h = census::mix(h, list.dag.edges);
            for (std::uint32_t i = 0; i < list.dag.n; ++i)
            {
                h = census::mix(h, nodeOf(list.comps[i]));
                h = census::mix(h, list.dag.indeg[i]);
                h = census::mix(h, list.dag.succ[i].size());
                for (std::uint32_t j : list.dag.succ[i])
                    h = census::mix(h, j);
                h = census::mix(h, list.keyReads[i].count());
                for (NodeID k : list.keyReads[i])
                    h = census::mix(h, k);
                h = census::mix(h, list.keyAdds[i].count());
                for (NodeID k : list.keyAdds[i])
                    h = census::mix(h, k);
            }
            total += h;
        }
        std::fprintf(stderr, "AE_PRE_SCHEDULE_HASH lists=%zu hash=%016llx\n", preLists_.size(),
                     (unsigned long long)total);
    }
    if (std::getenv("AE_PRE_KINDS"))
        std::fprintf(stderr, "AE_PRE_KINDS edges=%llu raw=%llu war=%llu waw=%llu key=%llu storage_only=%llu "
                     "key_only=%llu closure_only=%llu closure_only_raw=%llu call_end=%llu loop_end=%llu\n",
                     (unsigned long long)pre::kindEdges, (unsigned long long)pre::kindRaw,
                     (unsigned long long)pre::kindWar, (unsigned long long)pre::kindWaw,
                     (unsigned long long)pre::kindKey, (unsigned long long)pre::kindStorageOnly,
                     (unsigned long long)pre::kindKeyOnly, (unsigned long long)pre::kindClosureOnly,
                     (unsigned long long)pre::kindClosureRaw, (unsigned long long)pre::kindCallEnd,
                     (unsigned long long)pre::kindLoopEnd);
    preDugBuild();
    if (!d074Plans_.empty())
        d074BindSets();
    if (schedCfgOn())
        std::fprintf(stderr, "AE_SCHED_CFG added_edges=%llu backward=%llu\n", (unsigned long long)cfgAdded,
                     (unsigned long long)cfgBackward);
    std::fprintf(stderr, "AE_PRE_SCHEDULE lists=%llu components=%llu edges=%llu longest_sum=%llu seconds=%.3f "
                 "ovl_trimmed_funs=%zu ovl_trimmed_writes=%llu\n",
                 (unsigned long long)lists, (unsigned long long)components,
                 (unsigned long long)edges, (unsigned long long)depth, seconds,
                 ovlTrimmed.size(), (unsigned long long)trimmedNodes);
    if (!commonRows.empty())
    {
        std::vector<const CommonRow*> rows;
        for (const CommonRow& row : commonRows)
            if (row.writerComps || row.readerComps || row.fanIn)
                rows.push_back(&row);
        std::sort(rows.begin(), rows.end(), [](const CommonRow* a, const CommonRow* b)
        {
            return a->serial != b->serial ? a->serial > b->serial : a->fun->getId() < b->fun->getId();
        });
        std::fprintf(stderr, "AE_PRE_COMMON shared_funs=%zu touched=%zu\n", commonRows.size(), rows.size());
        for (const CommonRow* row : rows)
            std::fprintf(stderr, "AE_PRE_COMMON fun=%s root=%d recursive=%d nodes=%llu sites_out=%llu sites_in=%llu "
                         "fan_in=%llu writer_comps=%llu reader_comps=%llu lists_2plus=%llu serial=%llu\n",
                         row->fun->getName().c_str(), row->root ? 1 : 0, row->recursive ? 1 : 0,
                         (unsigned long long)row->nodes, (unsigned long long)row->sitesOutside,
                         (unsigned long long)row->sitesInside, (unsigned long long)row->fanIn,
                         (unsigned long long)row->writerComps, (unsigned long long)row->readerComps,
                         (unsigned long long)row->lists2, (unsigned long long)row->serial);
    }
}

std::string AbstractInterpretation::preVarName(NodeID id) const
{
    const auto found = preVarNames_.find(id);
    return found != preVarNames_.end() ? found->second : std::to_string(id);
}

std::string AbstractInterpretation::preObjectName(NodeID id) const
{
    if (!svfir->hasGNode(id))
        return "x" + std::to_string(id);
    if (const auto* field = SVFUtil::dyn_cast<GepObjVar>(svfir->getSVFVar(id)))
        return "f" + preVarName(field->getBaseNode()) + "." +
               std::to_string(field->getConstantFieldIdx());
    return "o" + preVarName(id);
}

void AbstractInterpretation::preDigestNode(const ICFGNode*, std::vector<std::string>&) const {}

namespace
{
std::uint64_t digestFnv(std::uint64_t hash, const std::string& text)
{
    for (unsigned char c : text)
        hash = (hash ^ c) * 1099511628211ULL;
    return (hash ^ 0xff) * 1099511628211ULL;
}
constexpr std::uint64_t digestSeed = 1469598103934665603ULL;
} // namespace

void AbstractInterpretation::preDigestNames()
{
    // Rank variables and nodes inside their function; field objects are
    // named through their base, and functions by name. Under overlays this
    // runs before the phase and again at the end: variables created between
    // get larger ids, so the earlier names keep their ranks.
    Map<std::string, std::uint32_t> varRank, nodeRank;
    std::vector<NodeID> varIds;
    for (const auto& [id, var] : *svfir)
        if (!SVFUtil::isa<GepObjVar>(var))
            varIds.push_back(id);
    std::sort(varIds.begin(), varIds.end());
    // Variables outside functions (globals, including linked library bodies,
    // whose ids change between processes) by name and kind when that is unique.
    Map<std::string, std::uint32_t> globalNames;
    const auto globalName = [](const SVFVar* var)
    {
        return var->getName().empty() ? std::string()
               : "@" + var->getName() + ":" + std::to_string(static_cast<int>(var->getNodeKind()));
    };
    for (NodeID id : varIds)
    {
        const SVFVar* var = svfir->getSVFVar(id);
        if (!SVFUtil::isa<FunObjVar>(var) && !var->getFunction())
            ++globalNames[globalName(var)];
    }
    for (NodeID id : varIds)
    {
        const SVFVar* var = svfir->getSVFVar(id);
        if (const auto* function = SVFUtil::dyn_cast<FunObjVar>(var))
            preVarNames_[id] = "F" + function->getName();
        else if (const FunObjVar* function = var->getFunction())
            preVarNames_[id] = function->getName() + "#" +
                               std::to_string(varRank[function->getName()]++);
        else if (const std::string name = globalName(var); !name.empty() && globalNames[name] == 1)
            preVarNames_[id] = name;
    }
    if (const char* path = std::getenv("AE_PRE_DIGEST_NAMES"))
    {
        std::ofstream names(path);
        for (const auto& [id, name] : preVarNames_)
            names << id << " " << name << "\n";
    }
    if (const char* describe = std::getenv("AE_PRE_DIGEST_DESCRIBE"))
        for (const char* p = describe; *p;)
        {
            char* end = nullptr;
            const NodeID id = static_cast<NodeID>(std::strtoul(p, &end, 10));
            if (svfir->hasGNode(id))
            {
                std::string text = svfir->getSVFVar(id)->toString();
                std::replace(text.begin(), text.end(), '\n', ' ');
                std::fprintf(stderr, "AE_PRE_DIGEST_DESCRIBE %u kind=%d %s\n", id,
                             static_cast<int>(svfir->getSVFVar(id)->getNodeKind()), text.substr(0, 300).c_str());
            }
            p = *end ? end + 1 : end;
        }
    std::vector<NodeID> nodeIds;
    for (const auto& [id, node] : *icfg)
        nodeIds.push_back(id);
    std::sort(nodeIds.begin(), nodeIds.end());
    for (NodeID id : nodeIds)
    {
        const ICFGNode* node = icfg->getICFGNode(id);
        preNodeNames_[id] = node->getFun()
                            ? node->getFun()->getName() + "#" +
                            std::to_string(nodeRank[node->getFun()->getName()]++)
                            : std::to_string(id);
    }
}

void AbstractInterpretation::preDigestLines(const ICFGNode* node, std::vector<std::string>& lines) const
{
    const auto addresses = [&](const SVF::AddressSet& set)
    {
        if (set.isBottom())
            return std::string("A_bot");
        if (set.isTop())
            return std::string("A_top");
        // A set with every object has no enumeration; null and raw stay explicit.
        if (set.hasUnknownObject())
            return std::string("A_allobj") + (set.contains(SVF::Location::null()) ? " null" : "") +
                   (set.mayContainRawAddress() ? " raw" : "");
        std::vector<std::string> names;
        for (SVF::Location location : set)
            names.push_back(location.isNull() ? "null"
                            : location.isSearchInterior() ? "interior" : preObjectName(location.id()));
        std::sort(names.begin(), names.end());
        std::string out = set.isObjectTop() ? "A_objtop" : set.isRawTop() ? "A_rawtop" : "A";
        out += set.hasUnknownObject() ? "?" : "";
        for (const std::string& name : names)
            out += " " + name;
        return out;
    };
    const auto found = std::as_const(abstractTrace_).find(node);
    if (found != abstractTrace_.end())
    {
        const State& state = found->second;
        if (state.isBottomDomain())
            lines.push_back("S_bottom");
        else
            for (SVF::Variable variable : state.initializedVariables())
            {
                const std::string name = variable.role() == SVF::Variable::Role::ObjectContent
                                         ? "c" + preObjectName(variable.id())
                                         : "v" + preVarName(variable.id());
                const auto facets = state.coordinateInitialization(variable);
                lines.push_back(name + " " + state.interval(variable).toString() + " " +
                                addresses(state.addressSet(variable)) + " i" +
                                std::to_string(static_cast<int>(facets.numeric)) +
                                std::to_string(static_cast<int>(facets.address)));
            }
    }
    const auto defined = std::as_const(definedValues_).find(node);
    if (defined != definedValues_.end())
    {
        std::ostringstream out;
        out << "D";
        std::vector<std::string> names;
        for (NodeID var : defined->second)
            names.push_back(preVarName(var));
        std::sort(names.begin(), names.end());
        for (const std::string& name : names)
            out << " " << name;
        lines.push_back(out.str());
    }
    preDigestNode(node, lines);
    std::sort(lines.begin(), lines.end());
}

namespace
{
std::string digestText(const ICFGNode* node, const std::vector<std::string>& lines)
{
    std::string info = node->toString();
    std::replace(info.begin(), info.end(), '\n', ' ');
    std::string text = "  N " + std::to_string(node->getId()) + " " + info.substr(0, 160) + "\n";
    for (const std::string& line : lines)
        text += "  " + line + "\n";
    return text;
}
} // namespace

namespace
{
std::string digestStateText(const AbstractInterpretation::State& state)
{
    // The node digests' canonical form (initialized variables only): equal states give equal text whatever
    // entries their maps hold explicitly. Lifetimes are left out, so distinct inputs may share a hash (a
    // collision shows as a difference, never as a false match).
    if (state.isBottom())
        return "S_bottom";
    std::string out = "S";
    for (const Variable variable : state.initializedVariables())
    {
        out += std::string(variable.role() == Variable::Role::ObjectContent ? " o" : " v") +
               std::to_string(variable.id()) + "{" + state.interval(variable).toString() + "|" +
               state.addressSet(variable).toString() + "|" +
               std::to_string(static_cast<int>(state.numericalInitialization().value(variable))) +
               std::to_string(static_cast<int>(state.addressInitialization().value(variable))) + "}";
    }
    if (std::getenv("AE_PRE_DIGEST_INPUT_LIFETIMES"))
        out += " L" + state.lifetimes().toString();
    return out;
}
} // namespace

void AbstractInterpretation::ovlDigestNoteInput(void* framePtr, const ExactProbe* probePtr) const
{
    static const bool byInput = std::getenv("AE_PRE_DIGEST_BY_INPUT") != nullptr;
    if (!byInput || !framePtr)
        return;
    if (!probePtr)
    {
        static_cast<ovl::Frame*>(framePtr)->digestInput = 0; // unkeyed: left out of input-keyed comparisons
        return;
    }
    const ExactProbe& probe = *probePtr;
    std::uint64_t hash = digestSeed;
    // The key's unit index is assigned in a run-dependent order: hash the callee's name and the rest of the key.
    const auto* frame = static_cast<const ovl::Frame*>(framePtr);
    std::string funName = "?";
    if (frame->fun >= 0 && static_cast<std::size_t>(frame->fun) < ovlFunNodes_.size() &&
            !ovlFunNodes_[frame->fun].empty())
        funName = ovlFunNodes_[frame->fun].front()->getFun()->getName();
    hash = digestFnv(hash, funName);
    for (std::size_t i = 1; i < probe.key.size(); ++i)
        hash = digestFnv(hash, std::to_string(probe.key[i]));
    hash = digestFnv(hash, digestStateText(probe.input.state));
    std::string bits = "D";
    for (const NodeID id : probe.input.definedValues)
        bits += " " + std::to_string(id);
    bits += " M";
    for (const NodeID id : probe.input.memorySupport)
        bits += " " + std::to_string(id);
    hash = digestFnv(hash, bits);
    for (const auto& [id, route] : probe.input.routes)
    {
        std::string support;
        for (const NodeID s : route.support)
            support += " " + std::to_string(s);
        hash = digestFnv(hash, "R" + std::to_string(id) + support + " " + digestStateText(route.state));
    }
    for (const auto& [interval, addresses] : probe.formals)
        hash = digestFnv(hash, "F" + interval.toString() + "|" + addresses.toString());
    static_cast<ovl::Frame*>(framePtr)->digestInput = hash;
    if (const char* textFile = std::getenv("AE_PRE_DIGEST_INPUT_TEXT"))
    {
        // Print-only: the text behind each input hash, to find parts that differ between runs.
        static std::mutex textLock;
        std::lock_guard<std::mutex> guard(textLock);
        static FILE* out = std::fopen(textFile, "w");
        if (out)
        {
            std::string text = funName + " ";
            for (std::size_t i = 1; i < probe.key.size(); ++i)
                text += std::to_string(probe.key[i]) + " ";
            text += "| " + digestStateText(probe.input.state) + " | " + bits;
            for (const auto& [id, route] : probe.input.routes)
            {
                text += " | R" + std::to_string(id);
                for (const NodeID s : route.support)
                    text += " " + std::to_string(s);
                text += " " + digestStateText(route.state);
            }
            for (const auto& [interval, addresses] : probe.formals)
                text += " | F" + interval.toString() + "|" + addresses.toString();
            std::fprintf(out, "%016llx\t%s\n", static_cast<unsigned long long>(hash), text.c_str());
            std::fflush(out);
        }
    }
}

void AbstractInterpretation::ovlDigestActivation(const void* framePtr)
{
    const auto* frame = static_cast<const ovl::Frame*>(framePtr);
    // The frame is the top of this thread's chain: its nodes resolve to it.
    const NodeID savedVia = ovl::via;
    ovl::Frame* savedForced = ovl::forced;
    ovl::via = 0;
    ovl::forced = nullptr;
    std::string context;
    for (const CallICFGNode* call : frame->context)
        context += (call ? preNodeNames_.at(call->getId()) : std::string("-")) + ">";
    const bool withText = std::getenv("AE_PRE_DIGEST_FILE") && std::getenv("AE_PRE_DIGEST_LINES");
    std::vector<OvlDigestNode> nodes;
    for (const ICFGNode* node : ovlFunNodes_[frame->fun])
    {
        std::vector<std::string> lines;
        preDigestLines(node, lines);
        if (lines.empty())
            continue;
        std::uint64_t hash = digestSeed;
        for (const std::string& line : lines)
            hash = digestFnv(hash, line);
        nodes.push_back(OvlDigestNode{preNodeNames_.at(node->getId()), hash,
                                      withText ? digestText(node, lines) : std::string()});
    }
    ovl::via = savedVia;
    ovl::forced = savedForced;
    std::lock_guard<std::mutex> guard(ovlDigestMutex_);
    ++ovlDigestActivations_;
    // AE_PRE_DIGEST_ALL (diagnostic): every activation, numbered within its call string.
    static const bool all = std::getenv("AE_PRE_DIGEST_ALL") != nullptr;
    if (all)
        context += "@" + std::to_string(ovlDigestCount_[context]++) + ">";
    // AE_PRE_DIGEST_BY_INPUT=1 (print-only, Boss #7819): one record per call string and entry digest (the
    // activation's input), so two runs compare the same activation wherever both ran it, whichever ran last.
    static const bool byInput = std::getenv("AE_PRE_DIGEST_BY_INPUT") != nullptr;
    if (byInput)
    {
        char text[24];
        std::snprintf(text, sizeof text, "@%016llx>", (unsigned long long)frame->digestInput);
        context += text;
    }
    ovlDigest_[context] = std::move(nodes);
}

void AbstractInterpretation::preDigest()
{
    if (!std::getenv("AE_PRE_DIGEST"))
        return;
    preDigestNames();
    std::unique_ptr<std::ofstream> file;
    if (const char* path = std::getenv("AE_PRE_DIGEST_FILE"))
        file = std::make_unique<std::ofstream>(path);
    const bool withText = file && std::getenv("AE_PRE_DIGEST_LINES");
    std::uint64_t total = digestSeed;
    std::size_t nodes = 0, entries = 0;
    std::vector<std::tuple<std::string, std::uint64_t, std::string>> records;
    for (const auto& [id, node] : *icfg)
    {
        // Overlay functions' nodes were digested per activation at commit;
        // their shared slots stay empty.
        if (ovlRan_ && id < ovl::funOf.size() && ovl::funOf[id] >= 0)
            continue;
        std::vector<std::string> lines;
        preDigestLines(node, lines);
        if (lines.empty())
            continue;
        std::uint64_t hash = digestSeed;
        for (const std::string& line : lines)
            hash = digestFnv(hash, line);
        ++nodes;
        entries += lines.size();
        records.emplace_back(preNodeNames_.at(id), hash, withText ? digestText(node, lines) : std::string());
    }
    std::size_t ovlNodes = 0;
    for (auto& [context, list] : ovlDigest_)
        for (OvlDigestNode& entry : list)
        {
            records.emplace_back(context + entry.node, entry.hash, std::move(entry.text));
            ++ovlNodes;
        }
    std::sort(records.begin(), records.end());
    for (const auto& [name, hash, text] : records)
    {
        total = digestFnv(total, name + ":" + std::to_string(hash));
        if (file)
            *file << name << " " << std::hex << hash << std::dec << "\n" << text;
    }
    std::fprintf(stderr, "AE_PRE_DIGEST total=%016llx nodes=%zu entries=%zu", (unsigned long long)total,
                 nodes, entries);
    if (ovlRan_)
        std::fprintf(stderr, " ovl_call_strings=%zu ovl_nodes=%zu ovl_activations=%llu", ovlDigest_.size(),
                     ovlNodes, (unsigned long long)ovlDigestActivations_);
    std::fprintf(stderr, "\n");
}

// ---------------------------------------------------------------------------------------------------------------
// AE_PRE_DUG (diagnostic, D-074 milestone 1, one thread): the intra-procedural dependence graph (scalar SSA defs,
// content and meta routes, CD parents; a call's return site depends on the call) and, per outermost ICFG WTO cycle,
// how much of its body lies on a non-trivial dependence SCC, with exclusive per-node times from the run.
namespace SVF
{
namespace dug
{
bool on()
{
    static const bool enabled = std::getenv("AE_PRE_DUG") != nullptr;
    return enabled;
}
static std::vector<double> nodeTime;
static std::vector<std::uint64_t> nodeVisits;
static std::unordered_map<const FunObjVar*, std::uint64_t> activations;
static std::vector<std::uint64_t> cycleRuns; // cycle head -> runs of its WTO cycle component
static std::vector<std::vector<std::uint32_t>> preds; // node -> same-function dependence predecessors
struct Frame
{
    NodeID node;
    std::chrono::steady_clock::time_point start;
    double child = 0;
};
static thread_local std::vector<Frame> stack;
void enter(NodeID node, bool visit)
{
    if (node >= nodeTime.size())
    {
        nodeTime.resize(node + 1, 0);
        nodeVisits.resize(node + 1, 0);
    }
    if (visit)
        ++nodeVisits[node];
    stack.push_back(Frame{node, std::chrono::steady_clock::now(), 0});
}
void leave()
{
    const Frame frame = stack.back();
    stack.pop_back();
    const double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - frame.start).count();
    nodeTime[frame.node] += elapsed - frame.child;
    if (!stack.empty())
        stack.back().child += elapsed;
}
void cycleRun(NodeID head)
{
    if (head >= cycleRuns.size())
        cycleRuns.resize(head + 1, 0);
    ++cycleRuns[head];
}
void visit(NodeID node)
{
    if (node >= nodeVisits.size())
    {
        nodeTime.resize(node + 1, 0);
        nodeVisits.resize(node + 1, 0);
    }
    ++nodeVisits[node];
}
void activation(const FunObjVar* fun)
{
    ++activations[fun];
}

/// Strongly connected components (iterative Tarjan) of the graph given by preds restricted to `nodes`.
static std::vector<std::vector<std::uint32_t>> sccs(const std::vector<std::uint32_t>& nodes,
        const std::vector<std::vector<std::uint32_t>>& in, std::vector<std::int32_t>& compOf)
{
    std::unordered_map<std::uint32_t, std::pair<std::uint32_t, std::uint32_t>> order;
    std::vector<std::uint32_t> stackNodes;
    std::unordered_set<std::uint32_t> onStack;
    std::vector<std::vector<std::uint32_t>> comps;
    std::uint32_t counter = 0;
    std::unordered_set<std::uint32_t> member(nodes.begin(), nodes.end());
    struct It { std::uint32_t v; std::size_t next; };
    for (std::uint32_t root : nodes)
    {
        if (order.count(root))
            continue;
        std::vector<It> frames{{root, 0}};
        order[root] = {counter, counter};
        ++counter;
        stackNodes.push_back(root);
        onStack.insert(root);
        while (!frames.empty())
        {
            It& top = frames.back();
            const std::vector<std::uint32_t>& next = top.v < in.size() ? in[top.v] : std::vector<std::uint32_t>{};
            if (top.next < next.size())
            {
                const std::uint32_t w = next[top.next++];
                if (!member.count(w))
                    continue;
                const auto seen = order.find(w);
                if (seen == order.end())
                {
                    order[w] = {counter, counter};
                    ++counter;
                    stackNodes.push_back(w);
                    onStack.insert(w);
                    frames.push_back({w, 0});
                }
                else if (onStack.count(w))
                    order[top.v].second = std::min(order[top.v].second, seen->second.first);
                continue;
            }
            const std::uint32_t v = top.v;
            frames.pop_back();
            const auto [index, low] = order.at(v);
            if (!frames.empty())
            {
                auto& parentLow = order[frames.back().v].second;
                parentLow = std::min(parentLow, low);
            }
            if (low != index)
                continue;
            std::vector<std::uint32_t> comp;
            for (std::uint32_t w = UINT32_MAX; w != v;)
            {
                w = stackNodes.back();
                stackNodes.pop_back();
                onStack.erase(w);
                compOf[w] = static_cast<std::int32_t>(comps.size());
                comp.push_back(w);
            }
            comps.push_back(std::move(comp));
        }
    }
    return comps; // reverse topological order of the graph whose edges go pred -> node
}

/// Depth of the recursive decomposition of one SCC (Sparrow's get_order: head = the member with the most in-edges
/// from inside, ties by smallest id; cut its in-edges from inside; recurse into the sub-SCCs).
static std::size_t depth(const std::vector<std::uint32_t>& comp, const std::vector<std::vector<std::uint32_t>>& in,
                         std::size_t level)
{
    if (comp.size() < 2 || level > 200)
        return level;
    std::unordered_set<std::uint32_t> member(comp.begin(), comp.end());
    std::uint32_t head = UINT32_MAX;
    std::size_t best = 0;
    for (std::uint32_t v : comp)
    {
        std::size_t k = 0;
        for (std::uint32_t u : in[v])
            k += member.count(u);
        if (k > best || (k == best && v < head))
        {
            best = k;
            head = v;
        }
    }
    std::vector<std::vector<std::uint32_t>> cut(in.size());
    for (std::uint32_t v : comp)
        if (v != head)
            for (std::uint32_t u : in[v])
                if (member.count(u))
                    cut[v].push_back(u);
    std::vector<std::int32_t> compOf(in.size(), -1);
    std::vector<std::uint32_t> rest;
    for (std::uint32_t v : comp)
        if (v != head)
            rest.push_back(v);
    std::size_t deepest = level + 1;
    for (const auto& sub : sccs(rest, cut, compOf))
        if (sub.size() >= 2)
            deepest = std::max(deepest, depth(sub, cut, level + 1));
    return deepest;
}
} // namespace dug
} // namespace SVF

void AbstractInterpretation::preDugBuild()
{
    if (!dug::on())
        return;
    const std::size_t n = icfg->getTotalNodeNum() + 1;
    dug::preds.assign(n, {});
    dug::nodeTime.assign(n, 0);
    dug::nodeVisits.assign(n, 0);
    dug::cycleRuns.assign(n, 0);
    preDugMode_ = true;
    for (const auto& [id, node] : *icfg)
    {
        if (!node->getFun() || id >= n)
            continue;
        NodeBS reads, writes;
        preNodeSets(node, reads, writes);
        std::vector<std::uint32_t>& in = dug::preds[id];
        for (NodeID u : reads)
        {
            if (u == id || u >= n)
                continue;
            const ICFGNode* source = icfg->getICFGNode(u);
            if (source && source->getFun() == node->getFun())
                in.push_back(u);
        }
        if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
            in.push_back(ret->getCallICFGNode()->getId());
        std::sort(in.begin(), in.end());
        in.erase(std::unique(in.begin(), in.end()), in.end());
    }
    preDugMode_ = false;
}

void AbstractInterpretation::preDugReport()
{
    if (!dug::on() || dug::preds.empty())
        return;
    const auto T = [](NodeID id) { return id < dug::nodeTime.size() ? dug::nodeTime[id] : 0.0; };
    const auto V = [](NodeID id) { return id < dug::nodeVisits.size() ? dug::nodeVisits[id] : 0; };
    std::vector<std::int32_t> compOf(dug::preds.size(), -1);
    // Successor lists for longest paths.
    struct LoopRow
    {
        std::string fun;
        NodeID head;
        std::size_t body = 0, onScc = 0, sccCount = 0, largest = 0;
        double time = 0, sccTime = 0;
    };
    std::vector<LoopRow> loops;
    std::map<std::string, std::uint64_t> hist;
    const auto bucket = [](std::size_t k) -> std::string
    {
        if (k <= 2) return "2";
        if (k <= 5) return "3-5";
        if (k <= 10) return "6-10";
        if (k <= 50) return "11-50";
        if (k <= 200) return "51-200";
        if (k <= 1000) return "201-1000";
        return ">1000";
    };
    double workW = 0, spanW = 0, workD = 0, spanD = 0, allTime = 0, loopTime = 0, loopSccTime = 0;
    std::size_t loopBody = 0, loopOnScc = 0, sccTotal = 0, sccMax = 0, depthMax = 0;
    std::vector<std::pair<double, std::string>> largestSccs;
    for (const auto& [fun, wto] : preAnalysis->getFuncToWTO())
    {
        // The function's own nodes, and its outermost cycles' bodies (own nodes only: intra-procedural).
        std::vector<const ICFGNode*> all;
        for (const ICFGWTOComp* comp : wto->getWTOComponents())
            collectNodes(comp, all);
        std::vector<std::uint32_t> nodes;
        std::unordered_map<std::uint32_t, std::int32_t> loopOf;
        std::vector<std::vector<std::uint32_t>> bodies;
        std::vector<NodeID> heads;
        for (const ICFGWTOComp* comp : wto->getWTOComponents())
        {
            std::vector<const ICFGNode*> part;
            collectNodes(comp, part);
            const auto* cycle = SVFUtil::dyn_cast<ICFGCycleWTO>(comp);
            if (cycle)
            {
                bodies.emplace_back();
                heads.push_back(cycle->head()->getICFGNode()->getId());
            }
            for (const ICFGNode* node : part)
            {
                if (node->getFun() != fun)
                    continue;
                const std::uint32_t id = node->getId();
                if (loopOf.count(id))
                    continue;
                nodes.push_back(id);
                loopOf[id] = cycle ? static_cast<std::int32_t>(bodies.size() - 1) : -1;
                if (cycle)
                    bodies.back().push_back(id);
            }
        }
        if (nodes.empty())
            continue;
        const auto comps = dug::sccs(nodes, dug::preds, compOf);
        const std::uint64_t acts = dug::activations.count(fun) ? dug::activations[fun] : 0;
        // Per-node cost if it ran once per activation (D-074: nodes on no cycle run once).
        const auto once = [&](std::uint32_t id)
        {
            const std::uint64_t v = V(id);
            return v > acts && acts > 0 ? T(id) * double(acts) / double(v) : T(id);
        };
        // Model D: each non-trivial SCC is one task (all its passes as now), every other node once.
        std::vector<double> weightD(comps.size(), 0);
        for (std::size_t c = 0; c < comps.size(); ++c)
        {
            if (comps[c].size() >= 2)
            {
                double t = 0;
                for (std::uint32_t id : comps[c])
                    t += T(id);
                weightD[c] = t;
                ++sccTotal;
                sccMax = std::max(sccMax, comps[c].size());
                depthMax = std::max(depthMax, dug::depth(comps[c], dug::preds, 0));
                ++hist[bucket(comps[c].size())];
                largestSccs.push_back({double(comps[c].size()), fun->getName() + " head-scc-of " +
                                       std::to_string(*std::min_element(comps[c].begin(), comps[c].end())) +
                                       " time=" + std::to_string(t)});
            }
            else
                weightD[c] = once(comps[c][0]);
        }
        // Longest path over the condensation (comps come in reverse topological order: preds' comps finish
        // first... Tarjan on pred edges: a comp is emitted after all comps it reaches via preds, i.e. its inputs).
        std::vector<double> finishD(comps.size(), 0);
        for (std::size_t c = 0; c < comps.size(); ++c)
        {
            double best = 0;
            for (std::uint32_t id : comps[c])
                for (std::uint32_t u : dug::preds[id])
                {
                    const std::int32_t cu = u < compOf.size() ? compOf[u] : -1;
                    if (cu >= 0 && static_cast<std::size_t>(cu) != c && loopOf.count(u))
                        best = std::max(best, finishD[cu]);
                }
            finishD[c] = best + weightD[c];
            workD += weightD[c];
            spanD = std::max(spanD, 0.0);
        }
        double fSpanD = 0;
        for (double f : finishD)
            fSpanD = std::max(fSpanD, f);
        // Model W: each outermost ICFG cycle is one task (its body's whole time), other nodes as measured. Group
        // = loop index or the node itself; the group graph is acyclic up to SCCs crossing loops, merged by Tarjan.
        std::vector<std::uint32_t> groupNodes;
        std::unordered_map<std::uint32_t, std::uint32_t> rep; // node -> representative node of its group
        for (std::uint32_t id : nodes)
        {
            const std::int32_t l = loopOf[id];
            rep[id] = l >= 0 ? bodies[l].front() : id;
        }
        std::vector<std::vector<std::uint32_t>> gin(dug::preds.size());
        std::vector<std::uint32_t> reps;
        for (std::uint32_t id : nodes)
        {
            if (rep[id] == id)
                reps.push_back(id);
            for (std::uint32_t u : dug::preds[id])
                if (rep.count(u) && rep[u] != rep[id])
                    gin[rep[id]].push_back(rep[u]);
        }
        std::vector<std::int32_t> gcompOf(dug::preds.size(), -1);
        const auto gcomps = dug::sccs(reps, gin, gcompOf);
        std::unordered_map<std::uint32_t, double> groupTime;
        for (std::uint32_t id : nodes)
            groupTime[rep[id]] += T(id);
        std::vector<double> finishW(gcomps.size(), 0);
        double fSpanW = 0;
        for (std::size_t c = 0; c < gcomps.size(); ++c)
        {
            double w = 0, best = 0;
            for (std::uint32_t r : gcomps[c])
            {
                w += groupTime[r];
                for (std::uint32_t u : gin[r])
                {
                    const std::int32_t cu = gcompOf[u];
                    if (cu >= 0 && static_cast<std::size_t>(cu) != c)
                        best = std::max(best, finishW[cu]);
                }
            }
            finishW[c] = best + w;
            fSpanW = std::max(fSpanW, finishW[c]);
            workW += w;
        }
        spanW += fSpanW;
        spanD += fSpanD;
        for (std::uint32_t id : nodes)
            allTime += T(id);
        // Per outermost loop.
        for (std::size_t l = 0; l < bodies.size(); ++l)
        {
            LoopRow row;
            row.fun = fun->getName();
            row.head = heads[l];
            row.body = bodies[l].size();
            std::set<std::int32_t> seen;
            for (std::uint32_t id : bodies[l])
            {
                row.time += T(id);
                const std::int32_t c = compOf[id];
                if (c >= 0 && comps[c].size() >= 2)
                {
                    ++row.onScc;
                    row.sccTime += T(id);
                    if (seen.insert(c).second)
                        row.largest = std::max(row.largest, comps[c].size());
                }
            }
            row.sccCount = seen.size();
            loopBody += row.body;
            loopOnScc += row.onScc;
            loopTime += row.time;
            loopSccTime += row.sccTime;
            loops.push_back(row);
        }
    }
    // Reviewer #6728 / Boss #6731: phase time inside recursive call cycles (member functions; in plain loops of a
    // member, i.e. on an intra-procedural CFG cycle, or not) and in plain loops outside recursion.
    {
        std::vector<std::vector<std::uint32_t>> cfgIn(dug::preds.size());
        std::vector<std::uint32_t> cfgNodes;
        for (const auto& [id, node] : *icfg)
        {
            if (!node->getFun() || id >= dug::preds.size())
                continue;
            cfgNodes.push_back(id);
            for (const ICFGEdge* edge : node->getInEdges())
                if (SVFUtil::isa<IntraCFGEdge>(edge) && edge->getSrcNode()->getFun() == node->getFun())
                    cfgIn[id].push_back(edge->getSrcNode()->getId());
            if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node))
                cfgIn[id].push_back(ret->getCallICFGNode()->getId());
        }
        std::vector<std::int32_t> cfgCompOf(dug::preds.size(), -1);
        const auto cfgComps = dug::sccs(cfgNodes, cfgIn, cfgCompOf);
        double recLoop = 0, recNoLoop = 0, plainLoop = 0, plainNoLoop = 0;
        for (std::uint32_t id : cfgNodes)
        {
            const bool inLoop = cfgCompOf[id] >= 0 && cfgComps[cfgCompOf[id]].size() >= 2;
            const bool rec = isRecursiveFun(icfg->getICFGNode(id)->getFun());
            (rec ? (inLoop ? recLoop : recNoLoop) : (inLoop ? plainLoop : plainNoLoop)) += T(id);
        }
        std::fprintf(stderr, "AE_PRE_DUG split recursive_in_plain_loops=%.3f recursive_outside_loops=%.3f "
                     "plain_loops=%.3f outside_loops=%.3f\n", recLoop, recNoLoop, plainLoop, plainNoLoop);
        // Recursion passes: WTO cycles whose body holds nodes of another function or its own entry (call cycles).
        for (const auto& [fun, wto] : preAnalysis->getFuncToWTO())
        {
            if (!isRecursiveFun(fun))
                continue;
            for (const ICFGWTOComp* comp : wto->getWTOComponents())
                if (const auto* cycle = SVFUtil::dyn_cast<ICFGCycleWTO>(comp))
                {
                    std::vector<const ICFGNode*> part;
                    collectNodes(comp, part);
                    bool interproc = false;
                    for (const ICFGNode* node : part)
                        interproc |= node->getFun() != fun || SVFUtil::isa<FunEntryICFGNode>(node);
                    const NodeID head = cycle->head()->getICFGNode()->getId();
                    const std::uint64_t runs = head < dug::cycleRuns.size() ? dug::cycleRuns[head] : 0;
                    if (!interproc || !runs)
                        continue;
                    double t = 0;
                    for (const ICFGNode* node : part)
                        t += T(node->getId());
                    std::fprintf(stderr, "AE_PRE_DUG recursion fun=%s head=%u nodes=%zu runs=%llu head_passes=%llu "
                                 "passes_per_run=%.2f body_time=%.3f\n", fun->getName().c_str(), head, part.size(),
                                 (unsigned long long)runs, (unsigned long long)V(head),
                                 double(V(head)) / double(runs), t);
                }
        }
    }
    std::fprintf(stderr, "AE_PRE_DUG time_all=%.3f loop_time=%.3f loop_scc_time=%.3f (%.1f%%) loop_body_nodes=%zu "
                 "on_scc=%zu (%.1f%%) loops=%zu sccs=%zu largest_scc=%zu\n", allTime, loopTime, loopSccTime,
                 loopTime > 0 ? 100 * loopSccTime / loopTime : 0.0, loopBody, loopOnScc,
                 loopBody ? 100.0 * loopOnScc / loopBody : 0.0, loops.size(), sccTotal, sccMax);
    std::fprintf(stderr, "AE_PRE_DUG span_model_W work=%.3f span_sum=%.3f parallelism=%.2f | model_D work=%.3f "
                 "span_sum=%.3f parallelism=%.2f | D/W work=%.2f span=%.2f\n", workW, spanW,
                 spanW > 0 ? workW / spanW : 0.0, workD, spanD, spanD > 0 ? workD / spanD : 0.0,
                 workW > 0 ? workD / workW : 0.0, spanW > 0 ? spanD / spanW : 0.0);
    std::fprintf(stderr, "AE_PRE_DUG decomposition_depth_max=%zu sccs_sharing_an_icfg_node=0 (node-level graph)\n",
                 depthMax);
    std::string h;
    for (const auto& [k, c] : hist)
        h += " " + k + ":" + std::to_string(c);
    std::fprintf(stderr, "AE_PRE_DUG scc_sizes%s\n", h.c_str());
    std::sort(loops.begin(), loops.end(), [](const LoopRow& a, const LoopRow& b)
    {
        return a.time != b.time ? a.time > b.time : a.head < b.head;
    });
    for (std::size_t i = 0; i < loops.size() && i < 15; ++i)
        std::fprintf(stderr, "AE_PRE_DUG loop fun=%s head=%u body=%zu on_scc=%zu sccs=%zu largest=%zu time=%.3f "
                     "scc_time=%.3f\n", loops[i].fun.c_str(), loops[i].head, loops[i].body, loops[i].onScc,
                     loops[i].sccCount, loops[i].largest, loops[i].time, loops[i].sccTime);
    std::sort(largestSccs.begin(), largestSccs.end(), [](const auto& a, const auto& b) { return a.first > b.first; });
    for (std::size_t i = 0; i < largestSccs.size() && i < 8; ++i)
        std::fprintf(stderr, "AE_PRE_DUG scc size=%.0f %s\n", largestSccs[i].first, largestSccs[i].second.c_str());
}

// D-074 (-ae-dep-order): iterate by dependence-graph SCCs inside a function (Room #6718, DUG-SCC.md).
namespace
{
/// A WTO whose components are given, not computed from the ICFG.
class DependenceWTO final : public ICFGWTO
{
public:
    DependenceWTO(const ICFGNode* entry, Set<const FunObjVar*> scc) : ICFGWTO(entry, std::move(scc)) {}
    const ICFGWTOComp* own(const ICFGWTOComp* comp)
    {
        _allComponents.insert(comp);
        if (const auto* cycle = SVFUtil::dyn_cast<ICFGCycleWTO>(comp))
            headRefToCycle[cycle->head()->getICFGNode()] = cycle;
        return comp;
    }
    void top(const ICFGWTOComp* comp)
    {
        _components.push_back(comp);
    }
};
} // namespace

namespace
{
bool d074VisitsOn()
{
    static const bool on = std::getenv("AE_D074_VISITS") != nullptr;
    return on;
}
std::vector<std::atomic<std::uint32_t>>& d074Visits()
{
    static std::vector<std::atomic<std::uint32_t>> visits;
    return visits;
}
} // namespace

void AbstractInterpretation::d074Visit(const ICFGNode* node)
{
    exactVisits().fetch_add(1, std::memory_order_relaxed);
    if (!d074VisitsOn() || node->getId() >= d074Visits().size())
        return;
    d074Visits()[node->getId()].fetch_add(1, std::memory_order_relaxed);
}

void AbstractInterpretation::d074Report()
{
    if (!d074VisitsOn())
        return;
    for (const auto& [id, node] : *icfg)
        if (id < d074Visits().size() && node->getFun() && d074Funs_.count(node->getFun()) && !node->getSVFStmts().empty())
            SVFUtil::errs() << "AE_D074_VISITS fun=" << node->getFun()->getName() << " node=" << id
                            << " visits=" << d074Visits()[id].load() << " " << node->getSourceLoc() << " "
                            << (*node->getSVFStmts().begin())->toString().substr(0, 60) << '\n';
}

void AbstractInterpretation::d074Rebuild()
{
    if (!RelationalOptions::DepOrder())
        return;
    if (const char* on = std::getenv("AE_D074"); on && std::string(on) == "0")
        return;
    const auto start = std::chrono::steady_clock::now();
    const std::size_t n = icfg->getTotalNodeNum() + 1;
    if (d074VisitsOn())
        d074Visits() = std::vector<std::atomic<std::uint32_t>>(n);
    std::vector<std::vector<std::uint32_t>> in(n);
    std::vector<char> self(n, 0), inOldCycle(n, 0), member(n, 0);
    std::vector<std::int32_t> compOf(n, -1);
    std::size_t funs = 0, nodesTotal = 0, oldCycleNodes = 0, sccNodes = 0, cycles = 0, selfLoops = 0, depthMax = 0,
                largest = 0, edges = 0, foreignDefs = 0;
    // Deterministic order over functions (by entry id).
    std::vector<std::pair<NodeID, const FunObjVar*>> order;
    for (const auto& [fun, wto] : preAnalysis->getFuncToWTO())
        order.emplace_back(icfg->getFunEntryICFGNode(fun)->getId(), fun);
    std::sort(order.begin(), order.end());
    for (const auto& [entryId, fun] : order)
    {
        const ICFGWTO* old = preAnalysis->getFuncToWTO().at(fun);
        bool recursive = false;
        for (const FunObjVar* member : old->scc)
            recursive |= isRecursiveFun(member);
        if (recursive || old->scc.size() != 1)
            continue; // recursive call cycles iterate as today (D-074; D-075 extends this)
        bool hasCycle = false;
        std::vector<const ICFGNode*> nodes;
        for (const ICFGWTOComp* comp : old->getWTOComponents())
        {
            if (const auto* cycle = SVFUtil::dyn_cast<ICFGCycleWTO>(comp))
            {
                hasCycle = true;
                std::vector<const ICFGNode*> inside;
                collectNodes(cycle, inside);
                for (const ICFGNode* node : inside)
                    inOldCycle[node->getId()] = 1;
                oldCycleNodes += inside.size();
            }
            collectNodes(comp, nodes);
        }
        if (!hasCycle)
            continue;
        ++funs;
        nodesTotal += nodes.size();
        std::vector<std::uint32_t> ids;
        ids.reserve(nodes.size());
        for (const ICFGNode* node : nodes)
        {
            ids.push_back(node->getId());
            member[node->getId()] = 1;
        }
        std::sort(ids.begin(), ids.end());
        // The graph: every read preNodeSets declares (the sets the access check verifies), between this function's
        // nodes. A call's read of its return site is the storage its copy joins into, not a dependence (the return
        // site reads the call).
        for (std::uint32_t id : ids)
        {
            const ICFGNode* node = icfg->getICFGNode(id);
            NodeBS reads, writes;
            preNodeSets(node, reads, writes);
            const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
            const NodeID ret = call ? call->getRetICFGNode()->getId() : NodeID(-1);
            std::vector<std::uint32_t>& preds = in[id];
            preds.clear();
            for (NodeID u : reads)
                if (u != id && u < n && member[u] && u != ret)
                    preds.push_back(u);
            edges += preds.size();
            self[id] = inOldCycle[id] && preSelfDependent(node);
        }
        // Recursive decomposition (Sparrow's get_order): an SCC of two or more nodes, or a self-dependent node,
        // becomes a cycle; its head is the member with the most in-edges from inside, ties by smallest id; the
        // rest is decomposed again with the head's in-edges cut. Tarjan returns sources first (pred -> node).
        auto* wto = new DependenceWTO(icfg->getFunEntryICFGNode(fun), old->scc);
        std::function<const ICFGWTOComp*(const std::vector<std::uint32_t>&, std::size_t)> make =
            [&](const std::vector<std::uint32_t>& comp, std::size_t level) -> const ICFGWTOComp*
        {
            if (comp.size() == 1 && !self[comp[0]])
                return wto->own(new ICFGSingletonWTO(icfg->getICFGNode(comp[0])));
            depthMax = std::max(depthMax, level + 1);
            ++cycles;
            if (comp.size() == 1)
                ++selfLoops;
            std::vector<std::uint32_t> sorted = comp;
            std::sort(sorted.begin(), sorted.end());
            std::unordered_set<std::uint32_t> set(sorted.begin(), sorted.end());
            // Reviewer #6941: a head widens only its own state, so it must store every value it defines. Members
            // that define a value stored at another node (sparse mapping) are not head candidates unless no member
            // qualifies; among candidates, most in-edges from inside, ties by smallest id.
            const auto storesOwn = [&](std::uint32_t v)
            {
                const ICFGNode* node = icfg->getICFGNode(v);
                for (const SVFStmt* stmt : node->getSVFStmts())
                {
                    if (SVFUtil::isa<StoreStmt>(stmt))
                        continue;
                    const ValVar* lhs = nullptr;
                    if (const auto* a = SVFUtil::dyn_cast<AssignStmt>(stmt))
                        lhs = SVFUtil::dyn_cast<ValVar>(a->getLHSVar());
                    else if (const auto* m = SVFUtil::dyn_cast<MultiOpndStmt>(stmt))
                        lhs = m->getRes();
                    if (lhs && d074DefSite(lhs) != node)
                        return false;
                }
                return true;
            };
            bool anyOwn = false;
            for (std::uint32_t v : sorted)
                anyOwn |= storesOwn(v);
            std::uint32_t head = UINT32_MAX;
            std::size_t best = 0;
            for (std::uint32_t v : sorted)
            {
                if (anyOwn && !storesOwn(v))
                    continue;
                std::size_t k = 0;
                for (std::uint32_t u : in[v])
                    k += set.count(u);
                if (head == UINT32_MAX || k > best)
                {
                    best = k;
                    head = v;
                }
            }
            std::vector<std::uint32_t> rest;
            for (std::uint32_t v : sorted)
                if (v != head)
                    rest.push_back(v);
            std::list<const ICFGWTOComp*> body;
            for (const auto& sub : dug::sccs(rest, in, compOf))
                body.push_back(make(sub, level + 1));
            Set<const ValVar*> defined;
            const ICFGNode* headNode = icfg->getICFGNode(head);
            for (const SVFStmt* stmt : headNode->getSVFStmts())
            {
                const ValVar* lhs = nullptr;
                if (const auto* a = SVFUtil::dyn_cast<AssignStmt>(stmt))
                    lhs = SVFUtil::dyn_cast<ValVar>(a->getLHSVar());
                else if (const auto* m = SVFUtil::dyn_cast<MultiOpndStmt>(stmt))
                    lhs = m->getRes();
                // Reviewer #6916: the head widens only values stored at the head itself, so the gather and
                // scatter of cloneCycleHeadState / widenCycleState touch no other member.
                if (SVFUtil::isa<StoreStmt>(stmt))
                    continue; // a store's LHS is its pointer, defined elsewhere
                if (lhs && d074DefSite(lhs) == headNode)
                    defined.insert(lhs);
                else if (lhs)
                {
                    ++foreignDefs;
                    if (std::getenv("AE_D074_DUMP"))
                        SVFUtil::errs() << "AE_D074_FOREIGN head=" << head << " " << stmt->toString().substr(0, 80)
                                        << " site=" << d074DefSite(lhs)->getId() << '\n';
                }
            }
            const auto* cycle = new ICFGCycleWTO(SVFUtil::cast<ICFGSingletonWTO>(wto->own(new ICFGSingletonWTO(headNode))),
                                                 std::move(body));
            preAnalysis->setCycleValVars(cycle, std::move(defined));
            d074Cycles_.insert(cycle);
            return wto->own(cycle);
        };
        for (const auto& comp : dug::sccs(ids, in, compOf))
        {
            if (comp.size() > 1 || self[comp[0]])
            {
                sccNodes += comp.size();
                largest = std::max(largest, comp.size());
            }
            const ICFGWTOComp* made = make(comp, 0);
            wto->top(made);
            const auto* top = SVFUtil::dyn_cast<ICFGCycleWTO>(made);
            if (!top)
                continue;
            // The worklist plan: members in decomposition order (head first, then the body, recursively).
            D074Plan& plan = d074Plans_[top];
            std::unordered_map<std::uint32_t, std::uint32_t> rank;
            std::function<void(const ICFGWTOComp*)> linear = [&](const ICFGWTOComp* c)
            {
                const ICFGNode* node;
                const ICFGCycleWTO* headOf = nullptr;
                if (const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(c))
                    node = single->getICFGNode();
                else
                {
                    headOf = SVFUtil::cast<ICFGCycleWTO>(c);
                    node = headOf->head()->getICFGNode();
                }
                rank[node->getId()] = static_cast<std::uint32_t>(plan.nodes.size());
                plan.nodes.push_back(node);
                plan.head.push_back(headOf);
                if (headOf)
                    for (const ICFGWTOComp* child : headOf->getWTOComponents())
                        linear(child);
            };
            linear(top);
            plan.succ.assign(plan.nodes.size(), {});
            for (std::uint32_t j = 0; j < plan.nodes.size(); ++j)
                for (std::uint32_t u : in[plan.nodes[j]->getId()])
                    if (const auto r = rank.find(u); r != rank.end())
                        plan.succ[r->second].push_back(j);
            for (auto& list : plan.succ)
            {
                std::sort(list.begin(), list.end());
                list.erase(std::unique(list.begin(), list.end()), list.end());
            }
            plan.reads.assign(plan.nodes.size(), nullptr);
            plan.writes.assign(plan.nodes.size(), nullptr);
            plan.sites.assign(plan.nodes.size(), {});
            for (std::uint32_t j = 0; j < plan.nodes.size(); ++j)
                for (const SVFStmt* stmt : plan.nodes[j]->getSVFStmts())
                {
                    if (SVFUtil::isa<StoreStmt>(stmt))
                        continue;
                    const ValVar* lhs = nullptr;
                    if (const auto* a = SVFUtil::dyn_cast<AssignStmt>(stmt))
                        lhs = SVFUtil::dyn_cast<ValVar>(a->getLHSVar());
                    else if (const auto* m = SVFUtil::dyn_cast<MultiOpndStmt>(stmt))
                        lhs = m->getRes();
                    const ICFGNode* site = lhs ? d074DefSite(lhs) : nullptr;
                    if (site && site != plan.nodes[j] &&
                            std::find(plan.sites[j].begin(), plan.sites[j].end(), site) == plan.sites[j].end())
                        plan.sites[j].push_back(site);
                }
        }
        if (wto->getWTOComponents().empty() ||
                !SVFUtil::isa<ICFGSingletonWTO>(wto->getWTOComponents().front()) ||
                SVFUtil::cast<ICFGSingletonWTO>(wto->getWTOComponents().front())->getICFGNode() !=
                icfg->getFunEntryICFGNode(fun))
        {
            SVFUtil::errs() << "AE_D074: the dependence order of " << fun->getName()
                            << " does not start at its entry\n";
            std::abort();
        }
        if (std::getenv("AE_D074_DUMP"))
        {
            std::function<void(const ICFGWTOComp*, int)> dump = [&](const ICFGWTOComp* comp, int level)
            {
                const auto line = [&](const ICFGNode* node, const char* tag)
                {
                    std::string preds;
                    for (std::uint32_t u : in[node->getId()])
                        preds += " " + std::to_string(u);
                    SVFUtil::errs() << "AE_D074_DUMP " << std::string(2 * level, ' ') << tag << node->getId()
                                    << " [" << preds << " ] " << node->toString().substr(0, 90) << '\n';
                };
                if (const auto* single = SVFUtil::dyn_cast<ICFGSingletonWTO>(comp))
                    return line(single->getICFGNode(), "");
                const auto* cycle = SVFUtil::cast<ICFGCycleWTO>(comp);
                line(cycle->head()->getICFGNode(), "HEAD ");
                for (const ICFGWTOComp* child : cycle->getWTOComponents())
                    dump(child, level + 1);
            };
            SVFUtil::errs() << "AE_D074_DUMP fun " << fun->getName() << '\n';
            for (const ICFGWTOComp* comp : wto->getWTOComponents())
                dump(comp, 0);
        }
        preAnalysis->replaceWTO(fun, wto);
        d074Funs_.insert(fun);
        for (std::uint32_t id : ids)
            member[id] = 0;
    }
    d074Refresh();
    SVFUtil::errs() << "AE_D074 funs=" << funs << " nodes=" << nodesTotal << " old_cycle_nodes=" << oldCycleNodes
                    << " scc_nodes=" << sccNodes << " cycles=" << cycles << " self_loops=" << selfLoops
                    << " largest=" << largest << " depth_max=" << depthMax << " edges=" << edges << " foreign_defs=" << foreignDefs << " seconds="
                    << std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() << '\n';
}

void AbstractInterpretation::d074BindSets()
{
    // W1: each member's accesses are checked against its own sets in the cycle lists the schedule built (a nested
    // head against its cycle's union, the outermost head against the enclosing task's).
    for (auto& [top, plan] : d074Plans_)
    {
        std::unordered_map<const ICFGNode*, std::uint32_t> rank;
        for (std::uint32_t i = 0; i < plan.nodes.size(); ++i)
            rank[plan.nodes[i]] = i;
        for (std::uint32_t i = 0; i < plan.nodes.size(); ++i)
        {
            const ICFGCycleWTO* cycle = plan.head[i];
            if (!cycle)
                continue;
            const PreList& list = preList(cycle);
            for (std::uint32_t k = 0; k < list.comps.size() && k < list.reads.size(); ++k)
            {
                const ICFGWTOComp* comp = list.comps[k];
                const ICFGNode* node = SVFUtil::isa<ICFGSingletonWTO>(comp)
                                       ? SVFUtil::cast<ICFGSingletonWTO>(comp)->getICFGNode()
                                       : SVFUtil::cast<ICFGCycleWTO>(comp)->head()->getICFGNode();
                const auto r = rank.find(node);
                if (r == rank.end())
                    continue;
                plan.reads[r->second] = &list.reads[k];
                plan.writes[r->second] = &list.writes[k];
            }
        }
    }
}

void AbstractInterpretation::d074RunScc(const ICFGCycleWTO* cycle, const D074Plan& plan)
{
    (void)cycle;
    static const bool pushAll = std::getenv("AE_D074_PUSH_ALL") && std::string(std::getenv("AE_D074_PUSH_ALL")) == "1";
    constexpr std::uint32_t narrowLimit = 3; // N-c: a fixed count per head, the same at every thread count
    const std::uint32_t n = static_cast<std::uint32_t>(plan.nodes.size());
    const u32_t widenDelay = Options::WidenDelay();
    std::vector<std::uint32_t> visits(n, 0), narrowings(n, 0);
    std::vector<char> widenOnly(n, 0);
    std::vector<LoopAddressGrowth> growth(n);
    struct RestoreGrowth
    {
        LoopAddressGrowth*& current;
        LoopAddressGrowth* saved;
        ~RestoreGrowth() { current = saved; }
    } restore{loopAddressGrowth_, loopAddressGrowth_};
    const auto phase = [&](bool narrowing)
    {
        // W3/W5: seeded with every member; popped in canonical rank, no duplicates.
        std::set<std::uint32_t> work;
        for (std::uint32_t i = 0; i < n; ++i)
            work.insert(i);
        while (!work.empty())
        {
            const std::uint32_t i = *work.begin();
            work.erase(work.begin());
            const ICFGNode* node = plan.nodes[i];
            const ICFGCycleWTO* headOf = plan.head[i];
            if (narrowing && headOf && narrowings[i] >= narrowLimit)
                continue; // W4: stopping at the bound is sound (values not recomputed are only larger)
            const bool had = hasAbsState(node);
            // Values the member defines but stores at another node: their states are part of its output.
            std::vector<std::optional<State>> siteBefore;
            if (!pushAll)
                for (const ICFGNode* site : plan.sites[i])
                    siteBefore.push_back(hasAbsState(site) ? std::optional<State>(state(site)) : std::nullopt);
            const auto sitesChanged = [&]()
            {
                for (std::size_t k = 0; k < siteBefore.size(); ++k)
                {
                    const ICFGNode* site = plan.sites[i][k];
                    if (hasAbsState(site) != siteBefore[k].has_value() ||
                            (siteBefore[k] && !state(site).isIdenticalTo(*siteBefore[k])))
                        return true;
                }
                return false;
            };
            std::unique_ptr<SVF::AbstractDomain> previous;
            std::optional<State> before;
            if (headOf && had)
                previous = cloneCycleHeadState(headOf);
            else if (!headOf && had && !pushAll)
                before.emplace(state(node));
            bool reached;
            {
                const bool own = pre::accessOn && plan.reads[i];
                if (own)
                    pre::accessPush(plan.reads[i], plan.writes[i], node->getId());
                reached = mergeStatesFromPredecessors(node);
                if (reached)
                    handleICFGNode(node);
                if (own)
                    pre::accessPop();
            }
            bool changed;
            if (!headOf)
                changed = pushAll ? reached : (hasAbsState(node) != had ||
                                               (before && hasAbsState(node) && !state(node).isIdenticalTo(*before)));
            else if (!hasAbsState(node))
                changed = false;
            else if (!previous)
                changed = true;
            else
            {
                loopAddressGrowth_ = &growth[i];
                const auto current = cloneCycleHeadState(headOf);
                if (!narrowing)
                {
                    if (visits[i] < std::max<u32_t>(1, widenDelay))
                        changed = cycleHeadDifference(*previous, *current) != 0;
                    else
                        changed = !widenCycleState(*previous, *current, headOf);
                }
                else if (widenOnly[i] || current->isSubsetOf(*previous) != CheckResult::True)
                {
                    // W4: narrow only when new <= old; otherwise widen (old join new, and termination) and stop
                    // narrowing this head.
                    widenOnly[i] = 1;
                    changed = !widenCycleState(*previous, *current, headOf);
                }
                else
                {
                    ++narrowings[i];
                    changed = !narrowCycleState(*previous, *current, headOf);
                }
            }
            if (!changed && !pushAll && !siteBefore.empty() && sitesChanged())
                changed = true;
            ++visits[i];
            if (changed)
                for (std::uint32_t j : plan.succ[i])
                    work.insert(j);
        }
    };
    phase(false);
    if (shouldApplyNarrowing(plan.nodes.front()->getFun()))
        phase(true);
}
