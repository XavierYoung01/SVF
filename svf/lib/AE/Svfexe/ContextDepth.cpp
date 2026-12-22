//===- ContextDepth.cpp -- -ae-context-depth=k for option C ---------------===//
//
// Paper 2's context parameter (Room #4845, #4910; context-depth-20261210/DESIGN.md).
// k = 0 is the merged engine; k >= 1 runs option C (per-activation frames, entry
// = the activating site) and stops creating activations below depth k. Depth
// counts the functions on the analysis stack, main included, as IKOS -cs does;
// calls between members of a recursive SCC never count. A call that would be
// deeper than k is an unknown call: its result is Top, every base its callees
// may write (W) gets a weak walk marker and Top at the return site, and every
// object they may free (F, from the model's free list) becomes may-freed. Every
// callee of such a call runs once more after the fixpoint, from a Top entry,
// in function-id order, so its checks are reported.
//
// Everything here depends on the call path only (the per-task call string),
// and W, F and the free set are built before the analysis and read-only after.
//
//===----------------------------------------------------------------------===//

#include "AE/Svfexe/AbstractInterpretation.h"
#include "AE/Svfexe/PreRuntime.h"
#include "AE/Svfexe/RelationalOptions.h"
#include "Graphs/CallGraph.h"
#include "Util/ExtAPI.h"
#include "Util/Options.h"
#include "WPA/Andersen.h"

#include <cstdio>
#include <cstdlib>
#include <limits>

using namespace SVF;
using namespace SVFUtil;

static const Option<std::string> ContextDepth(
    "ae-context-depth",
    "Context depth k (Room #4845): 0 = merged mode; k >= 1 or 'inf' = option C (needs its settings), with calls "
    "deeper than k (main is depth 1) treated as unknown calls. Default: inf under option C, else 0",
    "");

// v1.10 (Boss #5948, owner): -ae-context-post=false skips the post-pass below. Capped calls keep their Top result,
// weak/Top W and may-free F at the return site; only the later Top-entry runs of their callees go away. The flag is
// read only inside capPostPass, which runs only under capOn() (1 <= k < inf), so k = 0 and k = inf are unchanged.
static const Option<bool> ContextPost(
    "ae-context-post",
    "Under -ae-context-depth=k (1 <= k < inf), run every callee of a capped call once more after the fixpoint from a "
    "Top entry so its checks are reported (default true; v1.10 paper 2 uses false)",
    true);

// D-076 (owner, Room #6895/#6914): every call into a recursive call-graph SCC is an unknown call, through the cap
// path below (Top result, Top for W, may-freed F), and its callee is not analysed. On by default under -ae-dep-order;
// the v1.10 arm turns it on with -ae-recursive-top=on, so both arms run under the same rule.
static const Option<std::string> RecursiveTop(
    "ae-recursive-top",
    "D-076: calls into recursive call-graph SCCs return Top through the cap path and their callees are not "
    "analysed: on|off (default: on under -ae-dep-order, else off)",
    "");

bool AbstractInterpretation::recTopOn()
{
    static const bool on = []
    {
        const std::string text = RecursiveTop();
        if (text == "on" || text == "true")
            return true;
        if (text == "off" || text == "false")
            return false;
        if (!text.empty())
        {
            std::fprintf(stderr, "AE_RECURSIVE_TOP: expects on or off\n");
            std::exit(2);
        }
        return RelationalOptions::DepOrder();
    }();
    return on;
}

std::uint32_t AbstractInterpretation::capDepth()
{
    static const std::uint32_t k = []
    {
        const std::string text = ContextDepth();
        const bool c = entryCallerOnly();
        const auto fail = [](const char* message)
        {
            std::fprintf(stderr, "AE_CONTEXT_DEPTH: %s\n", message);
            std::exit(2);
        };
        if (text.empty())
            return c ? std::numeric_limits<std::uint32_t>::max() : 0u;
        std::uint32_t value = std::numeric_limits<std::uint32_t>::max();
        if (text != "inf")
        {
            char* end = nullptr;
            const unsigned long parsed = std::strtoul(text.c_str(), &end, 10);
            if (!end || *end || parsed >= std::numeric_limits<std::uint32_t>::max())
                fail("expects a number or 'inf'");
            value = static_cast<std::uint32_t>(parsed);
        }
        if (value == 0 && c)
            fail("k=0 is merged mode: run without option C's settings (AE_ACT_EMPTY, AE_ENTRY_CALLER, AE_OVL)");
        if (value != 0 && !c)
            fail("k>=1 needs option C's settings (AE_ACT_EMPTY=1 AE_ENTRY_CALLER=1 AE_OVL=1, -ae-sparse-routes)");
        if (value != 0 && Options::AESparsity() != AESparsity::Sparse)
            fail("k>=1 needs -ae-sparsity=sparse");
        return value;
    }();
    return k;
}

bool AbstractInterpretation::capOn()
{
    const std::uint32_t k = capDepth();
    return k != 0 && k != std::numeric_limits<std::uint32_t>::max();
}

std::vector<const FunObjVar*> AbstractInterpretation::capCallees(const CallICFGNode* call) const
{
    std::vector<const FunObjVar*> out;
    if (const FunObjVar* callee = call->getCalledFunction())
    {
        if (!callee->isDeclaration())
            out.push_back(callee);
        return out;
    }
    if (callGraph->hasIndCSCallees(call))
        for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
            if (!callee->isDeclaration() &&
                    !(preAnalysis->getPointerAnalysis()->isInRecursion(callee) &&
                      preAnalysis->getPointerAnalysis()->inSameCallGraphSCC(call->getCaller(), callee)))
                out.push_back(callee);
    std::sort(out.begin(), out.end(), [](const FunObjVar* a, const FunObjVar* b) { return a->getId() < b->getId(); });
    return out;
}

bool AbstractInterpretation::capCall(const CallICFGNode* call)
{
    // The current activation is at depth callContext().size() (handleFunction
    // pushes one entry per non-recursive activation, main included).
    const bool deep = capOn() && callContext().size() + 1 > capDepth();
    return (deep || recTopCall(call)) && !capCallees(call).empty();
}

bool AbstractInterpretation::cappedReturn(const ICFGNode* node)
{
    const auto* ret = SVFUtil::dyn_cast<RetICFGNode>(node);
    if (!ret)
        return false;
    const CallICFGNode* call = ret->getCallICFGNode();
    if (isExtCall(call) || skipRecursiveCall(call))
        return false;
    return capCall(call);
}

void AbstractInterpretation::capRecordTargets(const CallICFGNode* call)
{
    const auto callees = capCallees(call);
    capCalls_.fetch_add(1, std::memory_order_relaxed);
    std::lock_guard<std::mutex> guard(capTargetsMutex_);
    for (const FunObjVar* callee : callees)
        capTargets_.insert(callee->getId());
}

void AbstractInterpretation::capPrepare()
{
    auto* pta = preAnalysis->getPointerAnalysis();
    // The free models (AbsExtAPI.cpp, sse_free): each frees its first argument.
    static const std::set<std::string> freeList =
    {
        "VOS_MemFree", "cfree", "free", "free_all_mem", "freeaddrinfo", "gcry_mpi_release", "gcry_sexp_release",
        "globfree", "nhfree", "obstack_free", "safe_cfree", "safe_free", "safefree", "safexfree", "sm_free",
        "vim_free", "xfree", "SSL_CTX_free", "SSL_free", "XFree"
    };
    Map<std::string, NodeID> globals;
    for (auto it = svfir->begin(); it != svfir->end(); ++it)
        if (const auto* base = SVFUtil::dyn_cast<BaseObjVar>(it->second))
            if (base->isGlobalObj())
                globals.emplace(base->getName(), base->getId());
    // Bases reachable from a points-to set through the points-to sets of their fields.
    const auto reach = [&](const PointsTo& seeds, NodeBS& bases, bool& all)
    {
        if (pta->containBlackHoleNode(seeds))
        {
            all = true;
            return;
        }
        std::vector<NodeID> work;
        const auto add = [&](NodeID id)
        {
            if (svfir->isNullOrBlkObj(id) || !svfir->getObjVar(id))
                return;
            const BaseObjVar* base = svfir->getBaseObject(id);
            if (base && bases.test_and_set(base->getId()))
                work.push_back(base->getId());
        };
        for (NodeID id : seeds)
            add(id);
        while (!work.empty() && !all)
        {
            const BaseObjVar* base = svfir->getBaseObject(work.back());
            work.pop_back();
            NodeBS fields = svfir->getAllFieldsObjVars(base);
            fields.set(base->getId());
            for (NodeID field : fields)
            {
                const PointsTo& next = pta->getPts(field);
                if (pta->containBlackHoleNode(next))
                    all = true;
                for (NodeID id : next)
                    add(id);
            }
        }
    };
    Map<const FunObjVar*, std::set<const FunObjVar*>> calls;
    for (auto it = icfg->begin(); it != icfg->end(); ++it)
    {
        const ICFGNode* node = it->second;
        const FunObjVar* fun = node->getFun();
        if (!fun)
            continue;
        NodeBS& writes = capWrites_[fun];
        NodeBS& frees = capFrees_[fun];
        bool all = capWritesAll_.count(fun) != 0;
        for (const SVFStmt* statement : node->getSVFStmts())
            if (const auto* store = SVFUtil::dyn_cast<StoreStmt>(statement))
            {
                const PointsTo& targets = pta->getPts(store->getLHSVarID());
                if (pta->containBlackHoleNode(targets))
                    all = true;
                for (NodeID id : targets)
                    if (!svfir->isNullOrBlkObj(id) && svfir->getObjVar(id))
                        writes.set(svfir->getBaseObject(id)->getId());
            }
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
        {
            std::vector<const FunObjVar*> callees;
            if (const FunObjVar* callee = call->getCalledFunction())
                callees.push_back(callee);
            else if (callGraph->hasIndCSCallees(call))
                for (const FunObjVar* callee : callGraph->getIndCSCallees(call))
                    callees.push_back(callee);
            bool external = callees.empty() && !call->getCalledFunction();
            bool anyBody = false;
            NodeBS callExtra;
            bool callAll = false;
            for (const FunObjVar* callee : callees)
            {
                const bool body = !callee->isDeclaration();
                anyBody |= body;
                if (body)
                    calls[fun].insert(callee);
                // External models write through pointer arguments and named globals; an extapi body without a
                // write model also writes at the call (applyExternalWrites).
                if (!body || ExtAPI::getExtAPI()->externalWriteKind(callee) == ExtAPI::ExternalBody)
                {
                    external = true;
                    for (const std::string& name : ExtAPI::getExtAPI()->externalGlobalWrites(callee))
                    {
                        const auto found = globals.find(name);
                        if (found != globals.end())
                        {
                            writes.set(found->second);
                            callExtra.set(found->second);
                        }
                    }
                }
                if (freeList.count(callee->getName()) && call->arg_size() >= 1)
                    for (NodeID id : pta->getPts(call->getArgument(0)->getId()))
                        if (!svfir->isNullOrBlkObj(id) && svfir->getObjVar(id))
                            frees.set(id);
            }
            if (external)
                for (u32_t i = 0; i < call->arg_size(); ++i)
                    if (const SVFVar* argument = call->getArgument(i); argument && argument->isPointer())
                    {
                        reach(pta->getPts(argument->getId()), writes, all);
                        reach(pta->getPts(argument->getId()), callExtra, callAll);
                    }
            // D-076 R2: a call that is capped as a whole also stands for its external callees.
            if (external && anyBody)
                capCallExtra_[call->getId()] = {std::move(callExtra), callAll};
            if (recTopOn() && anyBody)
            {
                bool recursive = false, ownScc = false;
                for (const FunObjVar* callee : callees)
                {
                    if (callee->isDeclaration() || !pta->isInRecursion(callee))
                        continue;
                    recursive = true;
                    ownScc |= pta->inSameCallGraphSCC(fun, callee);
                }
                // A call inside the callee's own SCC only runs in a root recursive SCC, which iterates as before.
                if (recursive && !ownScc)
                    recTopCalls_.push_back(call->getId());
            }
        }
        if (all)
            capWritesAll_.insert(fun);
    }
    std::sort(recTopCalls_.begin(), recTopCalls_.end());
    recTopCalls_.erase(std::unique(recTopCalls_.begin(), recTopCalls_.end()), recTopCalls_.end());
    for (const auto& [fun, frees] : capFrees_)
        capProgramFrees_ |= frees;
    // Close over callees (Andersen's call graph).
    for (bool changed = true; changed;)
    {
        changed = false;
        for (const auto& [fun, callees] : calls)
            for (const FunObjVar* callee : callees)
            {
                if (callee == fun)
                    continue;
                if (capWritesAll_.count(callee) && capWritesAll_.insert(fun).second)
                    changed = true;
                changed |= (capWrites_[fun] |= capWrites_[callee]);
                changed |= (capFrees_[fun] |= capFrees_[callee]);
            }
    }
    std::uint64_t all = capWritesAll_.size();
    if (recTopOn())
    {
        std::uint64_t writeAll = 0, mixed = 0;
        for (NodeID id : recTopCalls_)
        {
            const auto* call = SVFUtil::cast<CallICFGNode>(icfg->getICFGNode(id));
            bool any = false;
            for (const FunObjVar* callee : capCallees(call))
                any |= capWritesAll_.count(callee) != 0;
            const auto extra = capCallExtra_.find(id);
            mixed += extra != capCallExtra_.end();
            writeAll += any || (extra != capCallExtra_.end() && extra->second.second);
        }
        std::fprintf(stderr, "AE_RECURSIVE_TOP calls=%zu write_all_calls=%llu mixed_external_calls=%llu\n",
                     recTopCalls_.size(), (unsigned long long)writeAll, (unsigned long long)mixed);
    }
    std::fprintf(stderr, "AE_CONTEXT_DEPTH k=%u functions=%zu write_all=%llu program_frees=%u\n", capDepth(),
                 capWrites_.size(), (unsigned long long)all, capProgramFrees_.count());
}

void AbstractInterpretation::capHavoc(const RetICFGNode* ret, const NodeBS& extraBases)
{
    const CallICFGNode* call = ret->getCallICFGNode();
    State& state = ensureState(ret);
    if (state.isBottom())
        return;
    NodeBS bases = extraBases;
    NodeBS frees;
    bool all = false;
    for (const FunObjVar* callee : capCallees(call))
    {
        if (const auto found = capWrites_.find(callee); found != capWrites_.end())
            bases |= found->second;
        if (const auto found = capFrees_.find(callee); found != capFrees_.end())
            frees |= found->second;
        all |= capWritesAll_.count(callee) != 0;
    }
    if (const auto extra = capCallExtra_.find(call->getId()); extra != capCallExtra_.end())
    {
        bases |= extra->second.first;
        all |= extra->second.second;
    }
    // Write-all: the layout is the schema every state shares (MemoryLayout), registered before the phase under
    // -ae-dep-order, so this weakens every registered object (Reviewer #6901 R4).
    if (all)
        for (const auto& [location, content] : state.memoryLayout().cells())
            if (const auto* object = objectAt(location))
                if (!svfir->isNullOrBlkObj(object->getId()))
                    bases.set(svfir->getBaseObject(object->getId())->getId());
    for (NodeID id : bases)
    {
        const BaseObjVar* base = svfir->getBaseObject(id);
        if (!base || svfir->isNullOrBlkObj(base->getId()))
            continue;
        NodeBS fields = svfir->getAllFieldsObjVars(base);
        fields.set(base->getId());
        for (NodeID field : fields)
            if (const auto* object = svfir->getObjVar(field))
                weakenMemoryCell(*object, AddressSet::bottom(), ret, WeakenBytes);
        recordWalk(ensureState(ret), *base, State::WeakWalk, fields, true);
    }
    State& after = ensureState(ret);
    for (NodeID id : frees)
        if (const auto* object = svfir->getObjVar(id))
        {
            after.lifetimes().release(adapter_.location(*object)); // may-freed (a join with the live path)
            if (State* shadow = after.writableChainShadow())
                shadow->lifetimes().release(adapter_.location(*object));
        }
}

bool AbstractInterpretation::capTopEntry(const ICFGNode* node)
{
    if (!capPostPassOn_.load(std::memory_order_relaxed) || !SVFUtil::isa<FunEntryICFGNode>(node) ||
            node->getFun() != capRootFun_)
        return false;
    const ComponentContext& context = callContext();
    return context.size() == 1 && context.back() == nullptr;
}

void AbstractInterpretation::capInstallTopEntry(const FunEntryICFGNode* entry)
{
    // Nothing from the global node: no initial values, no zero walks (Reviewer #4894 C). Under B every field then
    // reads Top. The program's free set is may-freed.
    State top = topState();
    for (NodeID id : capProgramFrees_)
        if (const auto* object = svfir->getObjVar(id))
            top.lifetimes().release(adapter_.location(*object)); // may-freed (a join with the live path)
    abstractTrace_.insert_or_assign(entry, std::move(top));
    definedValues_.insert_or_assign(entry, NodeBS{});
    for (const SVFVar* argument : entry->getFormalParms())
    {
        if (argument->isPointer())
            updateAddressSet(argument, blackHoleAddressSet(), entry);
        else
            updateInterval(argument, unknownInterval(argument), entry);
    }
}

void AbstractInterpretation::capPostPass()
{
    if (!ContextPost())
    {
        std::fprintf(stderr, "AE_CONTEXT_DEPTH_POST capped_calls=%llu roots=0 post=off\n",
                     (unsigned long long)capCalls_.load());
        return;
    }
    capPostPassOn_.store(true, std::memory_order_relaxed);
    std::set<NodeID> done;
    for (;;)
    {
        NodeID next = 0;
        bool found = false;
        {
            std::lock_guard<std::mutex> guard(capTargetsMutex_);
            for (NodeID id : capTargets_)
                if (!done.count(id))
                {
                    next = id;
                    found = true;
                    break;
                }
        }
        if (!found)
            break;
        done.insert(next);
        const auto* fun = SVFUtil::dyn_cast<FunObjVar>(svfir->getSVFVar(next));
        if (!fun || fun->isDeclaration())
            continue;
        capRootFun_ = fun;
        capRoots_.fetch_add(1, std::memory_order_relaxed);
        handleFunction(icfg->getFunEntryICFGNode(fun), nullptr);
        capRootFun_ = nullptr;
    }
    std::fprintf(stderr, "AE_CONTEXT_DEPTH_POST capped_calls=%llu roots=%llu\n",
                 (unsigned long long)capCalls_.load(), (unsigned long long)capRoots_.load());
}
