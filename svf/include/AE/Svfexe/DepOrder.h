//===- DepOrder.h -- the facet variable's def-use for the dependence order -===//
//
// DEP-ORDER.md (Boss #6196, #6219): reachability and bottom, lifetimes,
// allocation sizes and walk markers (F1-F4) form one facet variable. Writer
// nodes define it. Every other node is the identity on it and reads it at its
// facet sources: the nearest writers backward over unconditional intra
// in-edges. A non-writer's facets are then the join of its sources' facets.
//
//===----------------------------------------------------------------------===//

#ifndef AE_SVFEXE_DEPORDER_H_
#define AE_SVFEXE_DEPORDER_H_

#include "Graphs/ICFG.h"
#include "SVFValues/SVFStatements.h"
#include "SVFValues/SVFVariables.h"
#include "Util/ExtAPI.h"
#include "Util/SVFUtil.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <functional>
#include <vector>

namespace SVF
{

class DepFacets
{
public:
    enum Reason : std::uint8_t
    {
        NotWriter = 0,
        Global,     // the program's initial state
        Entry,      // activation (C: the activating site, entryJoins, caps)
        Exit,       // read by the return sites
        Ret,        // callee exits, RetCFGEdge conditions, capped return and capHavoc
        CondTarget, // refineBranchMemory: feasibility, refinement to bottom
        Head,       // back edges, widening and narrowing
        ExtCall,    // free, realloc, memset, zeroing and weakening models
        BodyCall,   // an ExternalBody write model applied at the call
        Alloc,      // recordAllocationSize (variable size), zeroMemoryObject (zero initialised), hosted argv (Reviewer #6222)
        Store,      // representWalkField, weak walks, s1WalkAll
        Fanin,      // more than MaxSources facet sources
        Cycle,      // a cycle of non-writers no head breaks (none expected)
        OtherEdge,  // a call or return in-edge into a node that is not an entry or a return site
        Forced,     // AE_DEP_FORCE (diagnostic): a node kind made a writer to locate a missing dependence
        NumReasons
    };
    static constexpr std::size_t MaxSources = 16;

    static const char* name(Reason r)
    {
        static const char* names[] = {"none", "global", "entry", "exit", "ret", "cond-target", "head", "ext-call",
                                      "body-call", "alloc", "store", "fanin", "cycle", "other-edge", "forced"};
        return names[r];
    }

    static bool conditional(const ICFGEdge* edge)
    {
        const auto* intra = SVFUtil::dyn_cast<IntraCFGEdge>(edge);
        return intra && intra->getCondition();
    }

    /// Classify every node and compute the facet sources. `heads` holds every WTO cycle head.
    /// `walkMarkers` false (-ae-walk-markers=false, D-067): stores and zero-initialised allocations write no facet.
    void build(const ICFG& icfg, const Set<const ICFGNode*>& heads,
               const std::function<bool(const CallICFGNode*)>& isExtCall, bool walkMarkers = true)
    {
        walkMarkers_ = walkMarkers;
        NodeID maxId = 0;
        for (const auto& item : icfg)
            maxId = std::max(maxId, item.first);
        reason_.assign(maxId + 1, NotWriter);
        sources_.assign(maxId + 1, {});
        counts_.fill(0);
        for (const auto& item : icfg)
            reason_[item.first] = staticReason(item.second, heads, isExtCall, walkMarkers_);

        // Kahn's order over the non-writers, edges from non-writer predecessors only.
        std::vector<std::uint32_t> pending(maxId + 1, 0);
        std::vector<const ICFGNode*> ready;
        for (const auto& item : icfg)
        {
            const ICFGNode* node = item.second;
            if (writer(node))
                continue;
            for (const ICFGEdge* edge : node->getInEdges())
                if (!writer(edge->getSrcNode()))
                    ++pending[item.first];
            if (!pending[item.first])
                ready.push_back(node);
        }
        std::size_t done = 0;
        while (!ready.empty())
        {
            const ICFGNode* node = ready.back();
            ready.pop_back();
            ++done;
            computeSources(node);
            for (const ICFGEdge* edge : node->getOutEdges())
            {
                const ICFGNode* next = edge->getDstNode();
                if (!writer(next) && !--pending[next->getId()])
                    ready.push_back(next);
            }
        }
        // Non-writers left over sit on or after a cycle without a head: make them writers (exact, coarser).
        bool leftover = false;
        for (const auto& item : icfg)
            if (!writer(item.second) && pending[item.first])
            {
                reason_[item.first] = Cycle;
                leftover = true;
            }
        if (leftover)
        {
            // Recompute every non-writer's sources in a fresh order (rare path).
            std::fill(pending.begin(), pending.end(), 0);
            ready.clear();
            for (const auto& item : icfg)
            {
                const ICFGNode* node = item.second;
                if (writer(node))
                    continue;
                for (const ICFGEdge* edge : node->getInEdges())
                    if (!writer(edge->getSrcNode()))
                        ++pending[item.first];
                if (!pending[item.first])
                    ready.push_back(node);
            }
            while (!ready.empty())
            {
                const ICFGNode* node = ready.back();
                ready.pop_back();
                computeSources(node);
                for (const ICFGEdge* edge : node->getOutEdges())
                {
                    const ICFGNode* next = edge->getDstNode();
                    if (!writer(next) && !--pending[next->getId()])
                        ready.push_back(next);
                }
            }
        }
        (void)done;
        for (const auto& item : icfg)
            ++counts_[reason_[item.first]];
    }

    Reason reason(const ICFGNode* node) const
    {
        return node->getId() < reason_.size() ? static_cast<Reason>(reason_[node->getId()]) : OtherEdge;
    }
    bool writer(const ICFGNode* node) const
    {
        return reason(node) != NotWriter;
    }
    /// The facet sources of a non-writer; empty for a writer.
    const std::vector<const ICFGNode*>& sources(const ICFGNode* node) const
    {
        return sources_[node->getId()];
    }
    /// The nodes a merge reads for one in-edge: the source itself, or, for an
    /// unconditional intra edge from a non-writer, that node's facet sources.
    template <typename F> void forEachEdgeSource(const ICFGEdge* edge, F&& f) const
    {
        const ICFGNode* source = edge->getSrcNode();
        if (!writer(source) && SVFUtil::isa<IntraCFGEdge>(edge) && !conditional(edge))
        {
            for (const ICFGNode* s : sources(source))
                f(s);
        }
        else
            f(source);
    }
    std::size_t count(Reason r) const
    {
        return counts_[r];
    }

private:
    static Reason staticReason(const ICFGNode* node, const Set<const ICFGNode*>& heads,
                               const std::function<bool(const CallICFGNode*)>& isExtCall, bool walkMarkers)
    {
        // AE_DEP_FORCE=<kinds> (diagnostic, comma separated): call, load, store, addr, gep, copy, all.
        static const std::string force = std::getenv("AE_DEP_FORCE") ? std::getenv("AE_DEP_FORCE") : "";
        if (!force.empty())
        {
            const auto has = [&](const char* kind) { return force.find(kind) != std::string::npos; };
            if (has("all"))
                return Forced;
            if (has("call") && SVFUtil::isa<CallICFGNode>(node))
                return Forced;
            for (const SVFStmt* stmt : node->getSVFStmts())
                if ((has("load") && SVFUtil::isa<LoadStmt>(stmt)) || (has("store") && SVFUtil::isa<StoreStmt>(stmt)) ||
                        (has("addr") && SVFUtil::isa<AddrStmt>(stmt)) || (has("gep") && SVFUtil::isa<GepStmt>(stmt)) ||
                        (has("copy") && SVFUtil::isa<CopyStmt>(stmt)))
                    return Forced;
        }
        if (SVFUtil::isa<GlobalICFGNode>(node))
            return Global;
        if (SVFUtil::isa<FunEntryICFGNode>(node))
            return Entry;
        if (SVFUtil::isa<FunExitICFGNode>(node))
            return Exit;
        if (SVFUtil::isa<RetICFGNode>(node))
            return Ret;
        if (heads.count(node))
            return Head;
        for (const ICFGEdge* edge : node->getInEdges())
        {
            if (!SVFUtil::isa<IntraCFGEdge>(edge))
                return OtherEdge;
            if (conditional(edge))
                return CondTarget;
        }
        if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(node))
        {
            if (isExtCall(call))
                return ExtCall;
            if (const FunObjVar* callee = call->getCalledFunction())
                if (ExtAPI::getExtAPI()->externalWriteKind(callee) == ExtAPI::ExternalBody)
                    return BodyCall;
        }
        for (const SVFStmt* stmt : node->getSVFStmts())
        {
            if (walkMarkers && SVFUtil::isa<StoreStmt>(stmt))
                return Store;
            if (const auto* addr = SVFUtil::dyn_cast<AddrStmt>(stmt))
            {
                if ((walkMarkers && addr->isZeroInitialized()) || addr->isHostedArgv())
                    return Alloc;
                const auto* base = SVFUtil::dyn_cast<BaseObjVar>(addr->getRHSVar());
                if (base && !base->isConstantByteSize() && !base->isBlackHoleObj() && !base->isFunction())
                    return Alloc;
            }
        }
        return NotWriter;
    }

    void computeSources(const ICFGNode* node)
    {
        std::vector<const ICFGNode*> result;
        for (const ICFGEdge* edge : node->getInEdges())
            forEachEdgeSource(edge, [&](const ICFGNode* s) { result.push_back(s); });
        std::sort(result.begin(), result.end(),
                  [](const ICFGNode* a, const ICFGNode* b) { return a->getId() < b->getId(); });
        result.erase(std::unique(result.begin(), result.end()), result.end());
        if (result.size() > MaxSources)
        {
            reason_[node->getId()] = Fanin;
            return;
        }
        sources_[node->getId()] = std::move(result);
    }

    std::vector<std::uint8_t> reason_;
    std::vector<std::vector<const ICFGNode*>> sources_;
    std::array<std::size_t, NumReasons> counts_{};
    bool walkMarkers_ = true;
};

} // namespace SVF

#endif // AE_SVFEXE_DEPORDER_H_
