//===- SparseObjGraph.cpp - Static packed Obj routes -----------------------===//

#include "Graphs/SparseObjGraph.h"

#include "Graphs/GraphPrinter.h"
#include "Graphs/SVFG.h"
#include "MemoryModel/PointerAnalysis.h"

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <deque>

using namespace SVF;

namespace
{
std::string baseName(const PAG& pag, NodeID base)
{
    const SVFVar* var = const_cast<PAG&>(pag).getGNode(base);
    std::string name = var ? var->getName() : "";
    return name.empty() ? "o" + std::to_string(base) : name;
}

std::string labelText(const PAG& pag, const NodeBS& bases)
{
    std::string out;
    for (NodeID base : bases)
        out += (out.empty() ? "" : ",") + baseName(pag, base);
    return out;
}
} // namespace

bool SVF::DepLifetimeSizeRoutes = false;
std::function<bool(const SVF::CallICFGNode*, SVF::NodeBS&)> SVF::DepCallPass;
const SVF::Set<const SVF::ICFGNode*>* SVF::LoopHeadStops = nullptr;
DepRouteCounts SVF::depRouteCounts;

const std::vector<std::string>& SVF::freeModelFunctions()
{
    static const std::vector<std::string> names =
    {
        "VOS_MemFree",       "cfree",        "free",
        "free_all_mem",      "freeaddrinfo", "gcry_mpi_release",
        "gcry_sexp_release", "globfree",     "nhfree",
        "obstack_free",      "safe_cfree",   "safe_free",
        "safefree",          "safexfree",    "sm_free",
        "vim_free",          "xfree",        "SSL_CTX_free",
        "SSL_free",          "XFree"
    };
    return names;
}

bool SVF::isFreeModelCall(const CallICFGNode* call, PointerAnalysis& pta)
{
    if (call->arg_size() < 1)
        return false;
    // I-011 hole A: with AE_I011=1, realloc frees its first argument too (AbsExtAPI), so its targets need the free's
    // lifetime routes (with true object sizes a constant-size block is otherwise in no lifetime route).
    static const bool model = [] { const char* e = std::getenv("AE_I011"); return e && std::string(e) == "1"; }();
    const auto isFree = [](const FunObjVar* fun)
    {
        const auto& names = freeModelFunctions();
        if (!fun)
            return false;
        if (model && (fun->getName() == "realloc" || fun->getName() == "reallocf" || fun->getName() == "reallocarray"))
            return true;
        return std::find(names.begin(), names.end(), fun->getName()) != names.end();
    };
    if (isFree(call->getCalledFunction()))
        return true;
    if (pta.hasIndCSCallees(call))
        for (const FunObjVar* callee : pta.getIndCSCallees(call))
            if (isFree(callee))
                return true;
    return false;
}

NodeBS SVF::depPtsBases(const PAG& pag, PointerAnalysis& pta, NodeID var)
{
    NodeBS bases;
    for (NodeID obj : pta.getPts(var))
        if (!pag.isNullOrBlkObj(obj))
            bases.set(pag.getBaseObject(obj)->getId());
    return bases;
}

namespace
{
bool freeLoadUses()
{
    static const bool model = [] { const char* e = std::getenv("AE_I011"); return e && std::string(e) == "1"; }();
    return model;
}
/// I-011 hole A (AE_I011=1): what a free-model call may free. A free of a pointer whose Andersen set is empty, holds
/// the black hole, or holds an unmodelled external's result (dummy object) may free any heap block (AbsExtAPI
/// freeAnyHeap); otherwise the bases it may point to.
NodeBS freeBases(const PAG& pag, PointerAnalysis& pta, const CallICFGNode* call)
{
    static const bool model = [] { const char* e = std::getenv("AE_I011"); return e && std::string(e) == "1"; }();
    const NodeID var = call->getArgument(0)->getId();
    const PointsTo& pts = pta.getPts(var);
    PAG& ir = const_cast<PAG&>(pag);
    if (!model || !(pts.empty() || pta.containBlackHoleNode(pts) ||
                    std::any_of(pts.begin(), pts.end(), [&](NodeID id) { return SVFUtil::isa<DummyObjVar>(ir.getGNode(id)); })))
        return depPtsBases(pag, pta, var);
    NodeBS bases;
    for (auto it = ir.begin(); it != ir.end(); ++it)
        if (const auto* base = SVFUtil::dyn_cast<BaseObjVar>(it->second))
            if (pta.isHeapMemObj(base->getId()) && !pag.isNullOrBlkObj(base->getId()))
                bases.set(base->getId());
    return bases;
}
} // namespace

NodeBS SVF::depLifetimeSizeBases(const PAG& pag, PointerAnalysis& pta)
{
    NodeBS bases;
    PAG& ir = const_cast<PAG&>(pag);
    for (auto it = ir.begin(); it != ir.end(); ++it)
    {
        // V: allocation sizes recorded at the AddrStmt (recordAllocationSize's test).
        if (const auto* base = SVFUtil::dyn_cast<BaseObjVar>(it->second))
            if (!base->isConstantByteSize() && !base->isBlackHoleObj() && !base->isFunction())
                bases.set(base->getId());
    }
    // F: what a free-model call may free.
    for (const CallICFGNode* call : ir.getCallSiteSet())
        if (isFreeModelCall(call, pta))
            bases |= freeBases(pag, pta, call);
    return bases;
}

std::string SparseObjEdge::toString() const
{
    std::ostringstream out;
    out << "edge " << getSrcID() << " -> " << getDstID() << " bases {";
    bool first = true;
    for (NodeID base : *bases)
    {
        out << (first ? "" : ",") << base;
        first = false;
    }
    out << "}";
    return out.str();
}

std::string SparseObjNode::toString() const
{
    std::ostringstream out;
    out << "node " << getId() << " ICFG " << location->getId();
    if (branch)
        out << " branch " << branch->getSrcNode()->getId()
            << " -> " << branch->getDstNode()->getId()
            << " label " << branch->getSuccessorCondValue();
    return out.str();
}

SparseObjGraph::SparseObjGraph(const SVFG& svfg, ICFG& graph,
                               PointerAnalysis& pointers, const PAG& ir,
                               bool passBranches, Set<const ICFGNode*> exits)
    : icfg(graph), pag(ir), pta(pointers), passBranches(passBranches),
      loopExits(std::move(exits))
{
    // Step 1: collect, for each base Obj, the ICFG locations of its events.
    Map<NodeID, Set<const ICFGNode*>> eventsByBase;
    for (auto it = svfg.begin(); it != svfg.end(); ++it)
    {
        const VFGNode* vfg = it->second;
        const ICFGNode* location = vfg->getICFGNode();
        // Only in-function SVFG nodes participate here; global entry routes
        // are connected below.
        if (location && location->getFun())
        {
            // An indirect call edge identifies the packed Obj passed to the
            // callee: C: f(&x) -> P: callee entry. Register both C and P as
            // events for x so intra-function routing stops and resumes there;
            // the interprocedural C -> P route is added here.
            for (const VFGEdge* edge : vfg->getInEdges())
            {
                if (const auto* call = SVFUtil::dyn_cast<CallIndSVFGEdge>(edge))
                {
                    const ICFGNode* caller = call->getSrcNode()->getICFGNode();
                    if (caller)
                    {
                        for (NodeID obj : call->getPointsTo())
                        {
                            if (!pag.isNullOrBlkObj(obj))
                            {
                                const NodeID base = pag.getBaseObject(obj)->getId();
                                eventsByBase[base].insert(caller);
                                eventsByBase[base].insert(location);
                                addRoute(base, caller, location, nullptr);
                            }
                        }
                    }
                }
            }

            // MRSVFGNode already supplies points-to objects. Group each by
            // base without modifying the SVFG or strong/weak update rules.
            const ValVar* pointer = nullptr;
            if (const auto* memory = SVFUtil::dyn_cast<MRSVFGNode>(vfg))
            {
                for (NodeID obj : memory->getPointsTo())
                    if (!pag.isNullOrBlkObj(obj))
                        eventsByBase[pag.getBaseObject(obj)->getId()].insert(location);
            }
            else if (const auto* address = SVFUtil::dyn_cast<AddrVFGNode>(vfg))
            {
                const auto* stmt = SVFUtil::cast<AddrStmt>(address->getSVFStmt());
                if (stmt->isZeroInitialized())
                    eventsByBase[pag.getBaseObject(stmt->getRHSVar()->getId())->getId()].insert(location);
            }
            else if (const auto* store = SVFUtil::dyn_cast<StoreVFGNode>(vfg))
                pointer = store->getLHSVar();
            else if (const auto* load = SVFUtil::dyn_cast<LoadVFGNode>(vfg))
                pointer = load->getRHSVar();

            // Resolve ordinary load/store targets with points-to analysis.
            // If p points to a[1], record a's base so a[0] and a[1] travel
            // through this location as one packed Obj.
            if (pointer)
            {
                for (NodeID obj : pta.getPts(pointer->getId()))
                    if (!pag.isNullOrBlkObj(obj))
                        eventsByBase[pag.getBaseObject(obj)->getId()].insert(location);
            }
        }
    }

    // Step 2: connect callee Obj outputs to the caller return location.
    // For C: f(&x); R: return from the call, a RetIndSVFGEdge for x gives
    // callee-output -> R, where AE can read the computed Obj value.
    for (auto it = icfg.begin(); it != icfg.end(); ++it)
    {
        if (const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(it->second))
        {
            for (const VFGNode* target : ret->getVFGNodes())
            {
                for (const VFGEdge* edge : target->getInEdges())
                {
                    if (const auto* output = SVFUtil::dyn_cast<RetIndSVFGEdge>(edge))
                    {
                        const ICFGNode* source = output->getSrcNode()->getICFGNode();
                        if (source)
                        {
                            for (NodeID obj : output->getPointsTo())
                            {
                                if (!pag.isNullOrBlkObj(obj))
                                {
                                    const NodeID base = pag.getBaseObject(obj)->getId();
                                    returnedGroups[ret].set(base);
                                    if (source->getFun())
                                        returnedGroupsByCallee[ret][source->getFun()].set(base);
                                    eventsByBase[base].insert(ret);
                                    if (source->getFun())
                                        eventsByBase[base].insert(source);
                                    addRoute(base, source, ret, nullptr);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    connectEvents(eventsByBase);
}

SparseObjGraph::SparseObjGraph(MetaRoutes, ICFG& graph, PointerAnalysis& pointers, const PAG& ir,
                               bool passBranches, Set<const ICFGNode*> exits)
    : icfg(graph), pag(ir), pta(pointers), passBranches(passBranches), meta(true),
      loopExits(std::move(exits))
{
    // The meta graph (-ae-dep-order item 3, Boss #6497/#6503): lifetime and size are their own SSA variables, so
    // their defs and uses split only these routes, never the content routes. Built from points-to alone.
    depRouteCounts = DepRouteCounts();
    const auto buildStart = std::chrono::steady_clock::now();
    const NodeBS lifetimeSizeBases = depLifetimeSizeBases(pag, pta);
    Map<NodeID, Set<const ICFGNode*>> eventsByBase;
    Map<const FunObjVar*, NodeBS> localMod, localRef;
    const auto note = [&](const ICFGNode* node, const NodeBS& bases, std::size_t* count, bool def, bool use)
    {
        // Only in-function nodes take part; globals reach function entries in connectEvents.
        if (bases.empty() || !node->getFun())
            return;
        for (NodeID base : bases)
        {
            eventsByBase[base].insert(node);
            if (count)
                ++*count;
        }
        if (def)
            localMod[node->getFun()] |= bases;
        if (use)
            localRef[node->getFun()] |= bases;
    };
    const auto inS = [&](NodeID var)
    {
        return depPtsBases(pag, pta, var) & lifetimeSizeBases;
    };
    // The defined callees of a call: its direct callee or its Andersen callees.
    const auto callees = [&](const CallICFGNode* call)
    {
        std::vector<const FunObjVar*> out;
        if (const FunObjVar* callee = call->getCalledFunction())
            out.push_back(callee);
        else if (pta.hasIndCSCallees(call))
            for (const FunObjVar* callee : pta.getIndCSCallees(call))
                out.push_back(callee);
        return out;
    };

    // e2: an allocation defines the size and starts the lifetime.
    PAG& mutablePag = const_cast<PAG&>(pag);
    for (auto it = mutablePag.begin(); it != mutablePag.end(); ++it)
    {
        const auto* base = SVFUtil::dyn_cast<BaseObjVar>(it->second);
        if (!base || !lifetimeSizeBases.test(base->getId()))
            continue;
        NodeBS one;
        one.set(base->getId());
        for (const SVFStmt* out : base->getOutEdges())
            if (const auto* address = SVFUtil::dyn_cast<AddrStmt>(out))
                if (const ICFGNode* node = address->getICFGNode())
                    note(node, one, &depRouteCounts.e2, true, false);
    }
    // e1, e3, e4 and the accesses.
    for (auto it = icfg.begin(); it != icfg.end(); ++it)
    {
        const ICFGNode* node = it->second;
        for (const SVFStmt* stmt : node->getSVFStmts())
        {
            if (const auto* gep = SVFUtil::dyn_cast<GepStmt>(stmt))
                note(node, inS(gep->getRHSVarID()), &depRouteCounts.e3, false, true);
            else if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(stmt))
            {
                note(node, inS(load->getRHSVarID()), nullptr, false, true);
                // I-011 hole C (Theorem 3, D1): the null-dereference query classifies a loaded pointer at its load
                // and reads its targets' lifetimes there (AEDetector, isFreedMemory), so that is a use too. Without
                // it a use after free through a pointer loaded from a stack slot read "live" (regress dep_uaf).
                if (freeLoadUses() && load->getLHSVar()->isPointer())
                    note(node, inS(load->getLHSVarID()), nullptr, false, true);
            }
            else if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(stmt))
                note(node, inS(store->getLHSVarID()), nullptr, false, true);
        }
        const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node);
        if (!call)
            continue;
        if (isFreeModelCall(call, pta))
            note(call, freeBases(pag, pta, call), &depRouteCounts.e1, true, true);
        bool external = false;
        for (const FunObjVar* callee : callees(call))
            external |= SVFUtil::isExtCall(callee);
        if (external)
        {
            // An external model may read the size and lifetime of what it is given, and may free or reallocate it.
            NodeBS bases;
            for (const ValVar* argument : call->getActualParms())
                bases |= inS(argument->getId());
            note(call, bases, &depRouteCounts.e4, true, true);
        }
    }

    // Meta summaries, closed over the call graph: what a function and its callees may define (mod) or read (ref),
    // without the function's own non-recursive stack objects (as MRGenerator::isNonLocalObject).
    const auto* sccs = pta.getCallGraphSCC();
    const auto isNonLocal = [&](NodeID id, const FunObjVar* fun)
    {
        const BaseObjVar* base = pag.getBaseObject(id);
        const auto* stack = SVFUtil::dyn_cast<StackObjVar>(base);
        if (!stack || stack->getFunction() != fun)
            return true;
        return !sccs || sccs->isInCycle(pta.getCallGraph()->getCallGraphNode(fun)->getId());
    };
    std::vector<const CallICFGNode*> calls;
    Map<const FunObjVar*, std::vector<const FunObjVar*>> callers;
    for (auto it = icfg.begin(); it != icfg.end(); ++it)
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(it->second))
            if (call->getFun())
            {
                calls.push_back(call);
                for (const FunObjVar* callee : callees(call))
                    if (!callee->isDeclaration())
                        callers[callee].push_back(call->getFun());
            }
    Map<const FunObjVar*, NodeBS> sumMod, sumRef;
    std::deque<const FunObjVar*> work;
    Set<const FunObjVar*> queued;
    const auto filtered = [&](const NodeBS& bases, const FunObjVar* fun)
    {
        NodeBS out;
        for (NodeID base : bases)
            if (isNonLocal(base, fun))
                out.set(base);
        return out;
    };
    for (const auto& [fun, bases] : localMod)
        if ((sumMod[fun] |= filtered(bases, fun)) && queued.insert(fun).second)
            work.push_back(fun);
    for (const auto& [fun, bases] : localRef)
        if ((sumRef[fun] |= filtered(bases, fun)) && queued.insert(fun).second)
            work.push_back(fun);
    while (!work.empty())
    {
        const FunObjVar* callee = work.front();
        work.pop_front();
        queued.erase(callee);
        const auto up = callers.find(callee);
        if (up == callers.end())
            continue;
        const NodeBS mod = sumMod[callee], ref = sumRef[callee];
        for (const FunObjVar* caller : up->second)
        {
            bool changed = sumMod[caller] |= filtered(mod, caller);
            changed |= sumRef[caller] |= filtered(ref, caller);
            if (changed && queued.insert(caller).second)
                work.push_back(caller);
        }
    }
    for (const auto& [fun, bases] : sumMod)
        depRouteCounts.modAdded += bases.count();
    for (const auto& [fun, bases] : sumRef)
        depRouteCounts.refAdded += bases.count();

    // Calls: into the callee for what it may define or read, back to the return site for what it may define.
    for (const CallICFGNode* call : calls)
    {
        const RetICFGNode* ret = call->getRetICFGNode();
        for (const FunObjVar* callee : callees(call))
        {
            if (callee->isDeclaration())
                continue;
            const ICFGNode* entry = icfg.getFunEntryICFGNode(callee);
            const ICFGNode* exit = icfg.getFunExitICFGNode(callee);
            const NodeBS in = sumMod[callee] | sumRef[callee];
            for (NodeID base : in)
            {
                eventsByBase[base].insert(call);
                eventsByBase[base].insert(entry);
                addRoute(base, call, entry, nullptr);
            }
            for (NodeID base : sumMod[callee])
            {
                eventsByBase[base].insert(exit);
                eventsByBase[base].insert(ret);
                returnedGroups[ret].set(base);
                returnedGroupsByCallee[ret][callee].set(base);
                addRoute(base, exit, ret, nullptr);
            }
        }
    }

    connectEvents(eventsByBase);
    if (DepLifetimeSizeRoutes)
        SVFUtil::errs() << "AE_DEP_EVENTS e1=" << depRouteCounts.e1 << " e2=" << depRouteCounts.e2
                        << " e3=" << depRouteCounts.e3 << " e4=" << depRouteCounts.e4
                        << " mod_added=" << depRouteCounts.modAdded << " ref_added=" << depRouteCounts.refAdded
                        << " meta_nodes=" << getTotalNodeNum() << " meta_edges=" << getTotalEdgeNum()
                        << " meta_build_ms=" << std::chrono::duration_cast<std::chrono::milliseconds>(
                            std::chrono::steady_clock::now() - buildStart).count() << "\n";
}

void SparseObjGraph::connectEvents(const Map<NodeID, Set<const ICFGNode*>>& eventsByBase)
{
    const auto connectStart = std::chrono::steady_clock::now();
    // Index events by location and by function: a base is routed inside a
    // function only if it has an event there (as in the per-base walk, whose
    // sources are the base's events and the entries of their functions).
    Map<const ICFGNode*, NodeBS> eventsAt;
    Map<const FunObjVar*, NodeBS> funBases;
    Set<NodeID> globalBases;
    // Bases in ascending id order: each NodeBS::set then appends at the end of its element list instead of
    // walking it from a random position (hash order made this loop quadratic on large programs, e.g. httpd).
    std::vector<NodeID> baseOrder;
    baseOrder.reserve(eventsByBase.size());
    for (const auto& entry : eventsByBase)
        baseOrder.push_back(entry.first);
    std::sort(baseOrder.begin(), baseOrder.end());
    for (NodeID base : baseOrder)
    {
        const Set<const ICFGNode*>& events = eventsByBase.at(base);
        if (pag.getBaseObject(base)->isGlobalObj())
            globalBases.insert(base);
        for (const ICFGNode* event : events)
        {
            eventsAt[event].set(base);
            funBases[event->getFun()].set(base);
        }
    }

    // Connect global objects from global initialization to function entries.
    if (!globalBases.empty())
    {
        NodeBS globals;
        for (NodeID base : globalBases)
            globals.set(base);
        const ICFGNode* global = icfg.getGlobalICFGNode();
        for (const ICFGEdge* edge : global->getOutEdges())
        {
            const ICFGNode* entry = edge->getDstNode();
            if (!SVFUtil::isa<FunEntryICFGNode>(entry))
                continue;
            const auto bases = funBases.find(entry->getFun());
            if (bases == funBases.end())
                continue;
            NodeBS label = globals & bases->second;
            if (!label.empty())
                addRoute(label, global, entry, nullptr);
        }
    }

    // Step 3: connect consecutive Obj events in ICFG order, one walk per
    // function carrying base sets.
    // Bucket the events by function once, keeping eventsAt's order, instead of scanning every event of the
    // program for each function (functions x events).
    Map<const FunObjVar*, std::vector<std::pair<const ICFGNode*, const NodeBS*>>> eventsByFun;
    for (const auto& event : eventsAt)
        eventsByFun[event.first->getFun()].push_back({event.first, &event.second});
    static const std::vector<std::pair<const ICFGNode*, const NodeBS*>> noEvents;
    // AE_ROUTES_SPLIT (print-only, Boss #7644/#7670): seconds indexing events, in the per-function walks (and the
    // largest single function's walk), and in finalize.
    static const bool split = std::getenv("AE_ROUTES_SPLIT") != nullptr;
    const auto walkStart = std::chrono::steady_clock::now();
    double longestWalk = 0;
    const FunObjVar* longestFun = nullptr;
    for (const auto& [fun, bases] : funBases)
    {
        const auto events = eventsByFun.find(fun);
        const auto one = split ? std::chrono::steady_clock::now() : std::chrono::steady_clock::time_point{};
        connectFunction(fun, bases, eventsAt, events == eventsByFun.end() ? noEvents : events->second);
        if (split)
        {
            const double t = std::chrono::duration<double>(std::chrono::steady_clock::now() - one).count();
            if (t > longestWalk)
            {
                longestWalk = t;
                longestFun = fun;
            }
        }
    }
    const auto finalizeStart = std::chrono::steady_clock::now();
    finalize();
    if (split)
        std::fprintf(stderr, "AE_ROUTES_SPLIT graph=%s index_s=%.3f walks_s=%.3f functions=%zu longest_walk_s=%.3f "
                     "longest_fun=%s finalize_s=%.3f\n", meta ? "meta" : "obj",
                     std::chrono::duration<double>(walkStart - connectStart).count(),
                     std::chrono::duration<double>(finalizeStart - walkStart).count(), funBases.size(), longestWalk,
                     longestFun ? longestFun->getName().c_str() : "-",
                     std::chrono::duration<double>(std::chrono::steady_clock::now() - finalizeStart).count());
}

SparseObjGraph::~SparseObjGraph() = default;

bool SparseObjGraph::isBranch(const ICFGNode* node) const
{
    // Only conditional intra-function ICFG edges count as branches.
    for (const ICFGEdge* out : node->getOutEdges())
    {
        const auto* intra = SVFUtil::dyn_cast<IntraCFGEdge>(out);
        if (intra && intra->getCondition())
            return true;
    }
    return false;
}

bool SparseObjGraph::isControlBoundary(const ICFGNode* node) const
{
    return isBranch(node) || SVFUtil::isa<CallICFGNode>(node) ||
           SVFUtil::isa<RetICFGNode>(node);
}

namespace
{
/// The load behind a value, directly or through one copy (as
/// AbstractInterpretation's findBackingLoad).
const LoadStmt* backingLoad(const SVFVar* var)
{
    if (var->getInEdges().empty())
        return nullptr;
    const SVFStmt* in = *var->getInEdges().begin();
    if (const auto* load = SVFUtil::dyn_cast<LoadStmt>(in))
        return load;
    if (const auto* copy = SVFUtil::dyn_cast<CopyStmt>(in))
    {
        const SVFVar* src = copy->getRHSVar();
        if (!src->getInEdges().empty())
            return SVFUtil::dyn_cast<LoadStmt>(*src->getInEdges().begin());
    }
    return nullptr;
}
} // namespace

const NodeBS& SparseObjGraph::getRefinable(const ICFGNode* node)
{
    if (meta) // a branch never refines a lifetime or a size
    {
        static const NodeBS none;
        return none;
    }
    auto [it, fresh] = refinable.try_emplace(node);
    if (!fresh)
        return it->second;
    NodeBS& out = it->second;
    for (const ICFGEdge* edge : node->getOutEdges())
    {
        const auto* intra = SVFUtil::dyn_cast<IntraCFGEdge>(edge);
        if (!intra || !intra->getCondition())
            continue;
        const SVFVar* cond = intra->getCondition();
        std::vector<const SVFVar*> values;
        if (!cond->getInEdges().empty())
        {
            if (const auto* cmp = SVFUtil::dyn_cast<CmpStmt>(*cond->getInEdges().begin()))
            {
                values.push_back(cmp->getOpVar(0));
                values.push_back(cmp->getOpVar(1));
            }
            else
                values.push_back(cond);
        }
        for (const SVFVar* value : values)
            if (const LoadStmt* load = backingLoad(value))
                for (NodeID obj : pta.getPts(load->getRHSVar()->getId()))
                    if (!pag.isNullOrBlkObj(obj))
                        out.set(pag.getBaseObject(obj)->getId());
    }
    return out;
}

void SparseObjGraph::noteArrival(const NodeBS& bases, const ICFGNode* source,
                                 const ICFGNode* target,
                                 const IntraCFGEdge* branch,
                                 const IntraCFGEdge* passedEdge)
{
    if (bases.empty())
        return;
    const NodeKey head = branch ? NodeKey{source, branch} : NodeKey{source, nullptr};
    Arrivals& entry = arrivalLabels[ {head, NodeKey{target, nullptr}}];
    if (passedEdge)
        entry.passed[passedEdge] |= bases;
    else
        entry.direct |= bases;
}

const SparseObjGraph::Arrivals* SparseObjGraph::getArrivals(const Edge* edge) const
{
    const auto it = arrivals.find(edge);
    return it == arrivals.end() ? nullptr : &it->second;
}

void SparseObjGraph::addRoute(NodeID base, const ICFGNode* source,
                              const ICFGNode* target,
                              const IntraCFGEdge* branch)
{
    NodeBS bases;
    bases.set(base);
    addRoute(bases, source, target, branch);
}

void SparseObjGraph::addRoute(const NodeBS& bases, const ICFGNode* source,
                              const ICFGNode* target,
                              const IntraCFGEdge* branch)
{
    // B: if (z > 0) { use(x); use(z); }. For base z the route is
    // B -> (B, true edge) -> Uz; AE refines B's state on the true edge
    // once and then reads every base labeled on (B, true edge) -> Uz.
    const NodeKey from{source, nullptr};
    const NodeKey to{target, nullptr};
    if (branch)
    {
        const NodeKey via{source, branch};
        routeLabels[ {from, via}] |= bases;
        routeLabels[ {via, to}] |= bases;
    }
    else
        routeLabels[ {from, to}] |= bases;
}

void SparseObjGraph::connectFunction(
    const FunObjVar* fun, const NodeBS& funBases,
    const Map<const ICFGNode*, NodeBS>& eventsAt,
    const std::vector<std::pair<const ICFGNode*, const NodeBS*>>& funEvents)
{
    // A source starts a route segment for some bases: their events, the
    // function entry, and the control boundaries they reach. Each source
    // processes only newly added bases; per base this is exactly the per-base
    // walk, since a base's walk does not depend on other bases.
    doneSources.clear();
    pendingSources.clear();
    sourceWorklist.clear();

    addSource(icfg.getFunEntryICFGNode(fun), funBases);
    for (const auto& [node, bases] : funEvents)
        addSource(node, *bases);

    while (!sourceWorklist.empty())
    {
        const ICFGNode* source = sourceWorklist.front();
        sourceWorklist.pop_front();
        NodeBS fresh = std::move(pendingSources[source]);
        pendingSources.erase(source);
        fresh.intersectWithComplement(doneSources[source]);
        if (fresh.empty())
            continue;
        doneSources[source] |= fresh;

        if (const CallICFGNode* call = SVFUtil::dyn_cast<CallICFGNode>(source))
        {
            connectCallBypass(call, fresh);
            continue;
        }
        for (const ICFGEdge* out : source->getOutEdges())
        {
            const IntraCFGEdge* intra = SVFUtil::dyn_cast<IntraCFGEdge>(out);
            if (!intra)
                continue;
            const IntraCFGEdge* branch = intra->getCondition() ? intra : nullptr;
            connectSegment(fun, source, intra->getDstNode(), branch, fresh,
                           eventsAt);
        }
    }
}

void SparseObjGraph::addSource(const ICFGNode* node, const NodeBS& bases)
{
    NodeBS fresh = bases;
    const auto done = doneSources.find(node);
    if (done != doneSources.end())
        fresh.intersectWithComplement(done->second);
    if (fresh.empty())
        return;
    NodeBS& waiting = pendingSources[node];
    if (waiting.empty())
        sourceWorklist.push_back(node);
    waiting |= fresh;
}

void SparseObjGraph::connectCallBypass(const CallICFGNode* call,
                                       const NodeBS& bases)
{
    // C may call f_write(&x) or f_noop(&x). If a callee has no return edge
    // for x, retain C -> R so that candidate carries the pre-call value; a
    // candidate with a return edge uses callee-output -> R.
    const RetICFGNode* ret = call->getRetICFGNode();
    NodeBS returned;
    const auto all = returnedGroups.find(ret);
    if (all != returnedGroups.end())
        returned = all->second;
    const auto byCallee = returnedGroupsByCallee.find(ret);
    for (const ICFGEdge* out : call->getOutEdges())
    {
        if (!SVFUtil::isa<CallCFGEdge>(out))
            continue;
        const NodeBS* calleeBases = nullptr;
        if (byCallee != returnedGroupsByCallee.end())
        {
            const auto callee = byCallee->second.find(out->getDstNode()->getFun());
            if (callee != byCallee->second.end())
                calleeBases = &callee->second;
        }
        if (calleeBases)
            returned &= *calleeBases;
        else
            returned.clear();
    }

    NodeBS bypass = bases;
    bypass.intersectWithComplement(returned);
    if (bypass.empty())
        return;
    // The return site is a control boundary: every bypassing base stops
    // there and starts its next segment.
    addRoute(bypass, call, ret, nullptr);
    addSource(ret, bypass);
}

void SparseObjGraph::connectSegment(
    const FunObjVar* fun, const ICFGNode* source, const ICFGNode* start,
    const IntraCFGEdge* branch, const NodeBS& bases,
    const Map<const ICFGNode*, NodeBS>& eventsAt)
{
    // Cross ordinary ICFG nodes between events, carrying the set of bases
    // still travelling. A base stops at its next event; every base stops at
    // a call or return, and at a branch unless passBranches holds, the branch
    // cannot refine it, and the walk has not passed a branch yet. A walk that
    // passed a branch carries that branch edge and notes it at each stop (J1).
    // A node is walked once per base without a passed edge, and once per base
    // and passed edge for bases that have not arrived there without one.
    struct Step
    {
        const ICFGNode* node;
        NodeBS travelling;
        const IntraCFGEdge* passedEdge;
        // D-073 option 2: these bases passed the call of this return site, so the return site is not a stop for them.
        bool throughCall = false;
    };
    std::map<std::pair<const ICFGNode*, const IntraCFGEdge*>, NodeBS> arrived;
    std::deque<Step> walk;
    walk.push_back({start, bases, nullptr});
    while (!walk.empty())
    {
        Step step = std::move(walk.front());
        walk.pop_front();
        const ICFGNode* current = step.node;
        NodeBS travelling = std::move(step.travelling);
        if (!current || current->getFun() != fun)
            continue;
        // AE_WPO_A (b): a loop head stops every base, like a call; no base passes it as a branch or a call.
        const bool loopHead = LoopHeadStops && LoopHeadStops->count(current);
        const bool boundary = loopHead || (isControlBoundary(current) &&
                                           !(step.throughCall && SVFUtil::isa<RetICFGNode>(current)));
        // A loop's exit test stays a stop: a base passing it would carry a
        // definition from the end of the loop's last iteration past the loop,
        // where v2.2 reads the exit branch's state from that iteration's start.
        const bool passable = boundary && !loopHead && passBranches && !step.passedEdge &&
                              isBranch(current) && !loopExits.count(current) &&
                              !SVFUtil::isa<CallICFGNode>(current) &&
                              !SVFUtil::isa<RetICFGNode>(current);
        // D-073 option 2: a base that only passes a call (no event at the call or its return site, not returned by
        // any callee, not in a capped call's write set) goes on past the return site without stopping.
        if (boundary && !loopHead && !meta && DepCallPass)
            if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(current))
            {
                auto cached = callPass.find(call);
                if (cached == callPass.end())
                {
                    NodeBS keep;
                    std::optional<NodeBS> allowed;
                    if (DepCallPass(call, keep))
                    {
                        const RetICFGNode* ret = call->getRetICFGNode();
                        keep |= getEvents(eventsAt, call);
                        keep |= getEvents(eventsAt, ret);
                        if (const auto r = returnedGroups.find(ret); r != returnedGroups.end())
                            keep |= r->second;
                        allowed = std::move(keep);
                    }
                    cached = callPass.emplace(call, std::move(allowed)).first;
                }
                if (cached->second)
                {
                    NodeBS through = travelling;
                    through.intersectWithComplement(*cached->second);
                    if (!through.empty())
                    {
                        travelling.intersectWithComplement(through);
                        Step next{call->getRetICFGNode(), std::move(through), step.passedEdge};
                        next.throughCall = true;
                        walk.push_back(std::move(next));
                        if (travelling.empty())
                            continue;
                    }
                }
            }
        if (passBranches)
        {
            // Record every arrival at a stop, before the per-node dedup.
            NodeBS stops = travelling & getEvents(eventsAt, current);
            if (passable)
                stops |= travelling & getRefinable(current);
            else if (boundary)
                stops |= travelling;
            noteArrival(stops, source, current, branch, step.passedEdge);
        }
        travelling.intersectWithComplement(arrived[{current, nullptr}]);
        if (step.passedEdge)
        {
            NodeBS& seen = arrived[{current, step.passedEdge}];
            travelling.intersectWithComplement(seen);
            seen |= travelling;
        }
        else
            arrived[{current, nullptr}] |= travelling;
        if (travelling.empty())
            continue;

        if (boundary)
        {
            NodeBS stop = travelling;
            if (passable)
            {
                stop &= getRefinable(current);
                stop |= travelling & getEvents(eventsAt, current);
            }
            if (!stop.empty())
            {
                addRoute(stop, source, current, branch);
                addSource(current, stop);
                travelling.intersectWithComplement(stop);
            }
            if (travelling.empty())
                continue;
            // Only a passable branch keeps bases travelling: they leave it
            // on each conditional edge, labelled with that edge.
            for (const ICFGEdge* next : current->getOutEdges())
                if (const IntraCFGEdge* intra = SVFUtil::dyn_cast<IntraCFGEdge>(next))
                    walk.push_back({intra->getDstNode(), travelling, intra});
            continue;
        }
        NodeBS stop = travelling & getEvents(eventsAt, current);
        if (!stop.empty())
        {
            addRoute(stop, source, current, branch);
            travelling.intersectWithComplement(stop);
        }
        if (travelling.empty())
            continue;
        for (const ICFGEdge* next : current->getOutEdges())
            if (const IntraCFGEdge* intra = SVFUtil::dyn_cast<IntraCFGEdge>(next))
                walk.push_back({intra->getDstNode(), travelling, step.passedEdge});
    }
}

const NodeBS& SparseObjGraph::getEvents(
    const Map<const ICFGNode*, NodeBS>& eventsAt, const ICFGNode* node)
{
    static const NodeBS empty;
    const auto it = eventsAt.find(node);
    return it == eventsAt.end() ? empty : it->second;
}

SparseObjGraph::Node* SparseObjGraph::getOrCreateNode(
    const ICFGNode* location, const IntraCFGEdge* branch)
{
    Node*& node = nodes[ {location, branch}];
    if (!node)
    {
        node = new Node(getTotalNodeNum(), location, branch);
        addGNode(node->getId(), node);
    }
    return node;
}

const NodeBS* SparseObjGraph::intern(const NodeBS& bases)
{
    u64_t hash = 1469598103934665603ULL;
    for (NodeID base : bases)
        hash = (hash ^ base) * 1099511628211ULL;
    auto& bucket = labels[hash];
    for (const auto& label : bucket)
        if (*label == bases)
            return label.get();
    bucket.push_back(std::make_unique<NodeBS>(bases));
    return bucket.back().get();
}

void SparseObjGraph::finalize()
{
    for (const auto& [key, bases] : routeLabels)
    {
        Node* source = getOrCreateNode(key.first.first, key.first.second);
        Node* target = getOrCreateNode(key.second.first, key.second.second);
        Edge* edge = new Edge(source, target, intern(bases));
        const bool addedOut = source->addOutgoingEdge(edge);
        const bool addedIn = target->addIncomingEdge(edge);
        assert(addedOut && addedIn);
        (void)addedOut;
        (void)addedIn;
        incEdgeNum();
        if (!target->branch)
            inputs[target->location].push_back(edge);
        // J1: keep the arrival record of an edge with a passed base.
        const auto noted = arrivalLabels.find(key);
        if (noted != arrivalLabels.end() && !noted->second.passed.empty())
            arrivals.emplace(edge, std::move(noted->second));
    }
    routeLabels.clear();
    arrivalLabels.clear();
}

const std::vector<const SparseObjGraph::Edge*>&
SparseObjGraph::getInputs(const ICFGNode* node) const
{
    static const std::vector<const Edge*> empty;
    const auto it = inputs.find(node);
    return it == inputs.end() ? empty : it->second;
}

std::string SparseObjGraph::toString() const
{
    std::ostringstream out;
    for (const auto& entry : *this)
        out << entry.second->toString() << '\n';
    for (const auto& entry : *this)
        for (const Edge* edge : entry.second->getOutEdges())
            out << edge->toString() << '\n';
    return out.str();
}

namespace SVF
{

template<>
struct DOTGraphTraits<SparseObjGraph*> : public DefaultDOTGraphTraits
{
    DOTGraphTraits(bool simple = false) : DefaultDOTGraphTraits(simple) {}

    static std::string getGraphName(SparseObjGraph*)
    {
        return "Sparse object routes";
    }

    static std::string getNodeLabel(SparseObjNode* node, SparseObjGraph*)
    {
        std::ostringstream out;
        const ICFGNode* loc = node->location;
        if (node->branch)
        {
            out << "branch ICFG" << loc->getId() << " -> ICFG"
                << node->branch->getDstNode()->getId() << " ["
                << (node->branch->getSuccessorCondValue() ? "true" : "false") << "]";
            return out.str();
        }
        out << "ICFG" << loc->getId();
        if (loc->getFun())
            out << " @" << loc->getFun()->getName();
        if (SVFUtil::isa<FunEntryICFGNode>(loc)) out << " (entry)";
        else if (SVFUtil::isa<FunExitICFGNode>(loc)) out << " (exit)";
        else if (SVFUtil::isa<CallICFGNode>(loc)) out << " (call)";
        else if (SVFUtil::isa<RetICFGNode>(loc)) out << " (ret)";
        else if (SVFUtil::isa<GlobalICFGNode>(loc)) out << " (global)";
        std::string kinds;
        for (const SVFStmt* stmt : loc->getSVFStmts())
        {
            const char* k = SVFUtil::isa<StoreStmt>(stmt) ? "store"
                            : SVFUtil::isa<LoadStmt>(stmt) ? "load"
                            : SVFUtil::isa<BranchStmt>(stmt) ? "branch" : nullptr;
            if (k && kinds.find(k) == std::string::npos)
                kinds += std::string(kinds.empty() ? "" : "+") + k;
        }
        std::string line;
        {
            const std::string src = loc->getSourceLoc();
            const size_t ln = src.find("\"ln\": ");
            if (ln != std::string::npos)
                line = src.substr(ln + 6, src.find_first_of(",}", ln + 6) - ln - 6);
        }
        if (!line.empty() && line != "0")
            out << " line " << line;
        if (!kinds.empty())
            out << "\n" << kinds;
        return out.str();
    }

    static std::string getNodeAttributes(SparseObjNode* node, SparseObjGraph*)
    {
        return node->branch ? "shape=diamond,style=filled,fillcolor=\"#ffedd5\""
               : "shape=box,style=filled,fillcolor=\"#dbeafe\"";
    }

    template <class EdgeIter>
    static std::string getEdgeAttributes(SparseObjNode* node, EdgeIter it,
                                         SparseObjGraph* graph)
    {
        const SparseObjEdge* edge = *(it.getCurrent());
        std::string label = labelText(graph->getPAG(), edge->getBases());
        std::string attr = "label=\"{" + label + "}\"";
        const SparseObjNode* target = edge->getDstNode();
        if (node->location->getFun() != target->location->getFun())
            attr += ",color=blue,style=dashed,fontcolor=blue";
        else if (node->branch || target->branch)
            attr += ",color=\"#c2410c\",fontcolor=\"#c2410c\"";
        return attr;
    }
};

} // namespace SVF

void SparseObjGraph::dump(const std::string& file)
{
    GraphPrinter::WriteGraphToFile(SVFUtil::outs(), file, this);
}
