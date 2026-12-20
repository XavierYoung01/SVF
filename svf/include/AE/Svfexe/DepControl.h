//===- DepControl.h -- reachability by control dependence (D-071, D-072) ---===//
//
// The dependence-order engine (-ae-dep-order) follows the owner's model
// (D-067, D-070, D-071, D-072; Room #6457, #6462), and nothing else:
//  1. Scalars: SSA def-use (values live at their definition nodes).
//  2. Memory: SparseObjGraph routes per object; memory SSA's may-def (chi)
//     dependences are kept as they are.
//  3. Lifetimes and allocation sizes: per-object values on the same routes.
//     A free defines the freed object's lifetime, an allocation its size, and
//     an access reads both along the object's route (route import in
//     FullSparseAbstractInterpretation::mergeStatesFromPredecessors).
//  4. Reachability: one value per basic block, at the block's first node, from
//     control dependence (this file); the block's other nodes read it there.
//  5. Nothing grows during the phase: -field-limit=0 only, every object and
//     static cell registered before the phase, walk markers off, absent-top on.
//  6. No other dependence: no whole-state chain (propagatedState carries only
//     the memory Top base).
//  7. Cycles as in v1.10: widening at WTO heads.
// AE_DEP_STRICT (one thread) keeps the old facet chain as a shadow in every
// state and aborts where the routes carry a weaker lifetime or size, or where
// the in-edge merge reaches a node control dependence does not.
//
// Under -ae-dep-order a node's reachability is one value per basic block,
// defined at the block's first ICFG node from control dependence:
//
//   reached(E) = (E's block post-dominates the entry block  && reached(FunEntry))
//              || OR over CD parents (branch b, edge b->s):  reached(b) && edge feasible at b
//
// and every other node of the block reads reached(E). Post-dominance is
// computed per function on its basic blocks with a virtual exit X: blocks with
// no successor (return, unreachable) and blocks that cannot reach an exit
// (infinite loops) get an edge to X, so post-dominance is total. Calls never
// cut a block (every call is treated as returning). A block with several CD
// parents is reached if any is (OR); every switch arm is its own edge.
//
// Soundness (covers v1.10's flow reachability): for a feasible path
// entry -> ... -> n, let b be the last node on it that n does not
// post-dominate; then n is CD on the path's edge out of b, b is reached (by
// induction) and that edge is feasible. If there is no such b, n
// post-dominates the entry block. Reviewer #6451 points 1 and 7.
//
//===----------------------------------------------------------------------===//

#ifndef SVF_AE_DEP_CONTROL_H
#define SVF_AE_DEP_CONTROL_H

#include "Graphs/BasicBlockG.h"
#include "Graphs/ICFG.h"
#include "SVFValues/SVFVariables.h"

#include <algorithm>
#include <cstddef>
#include <unordered_map>
#include <vector>

namespace SVF
{

class DepControl
{
public:
    struct Parents
    {
        bool fromEntry = false;                    // block post-dominates the entry block
        std::vector<const IntraCFGEdge*> edges;    // CD parent edges (branch node -> block's first node)
    };

    /// The first node of n's block, or nullptr (global node, function entry, nodes without a block).
    const ICFGNode* entryOf(const ICFGNode* node) const
    {
        const auto found = entryOf_.find(node);
        return found == entryOf_.end() ? nullptr : found->second;
    }
    /// CD parents of a block's first node (nullptr if none recorded).
    const Parents* parents(const ICFGNode* blockEntry) const
    {
        const auto found = parents_.find(blockEntry);
        return found == parents_.end() ? nullptr : &found->second;
    }
    std::size_t blocks() const { return blocks_; }
    std::size_t cdEdges() const { return cdEdges_; }
    std::size_t fakeExits() const { return fakeExits_; }
    std::size_t missingEdges() const { return missingEdges_; }

    void build(ICFG& icfg)
    {
        std::unordered_map<const FunObjVar*, bool> seen;
        for (const auto& item : icfg)
        {
            const FunObjVar* fun = item.second->getFun();
            if (!fun || seen[fun] || fun->isDeclaration() || !fun->hasBasicBlock())
                continue;
            seen[fun] = true;
            buildFunction(icfg, fun);
        }
        // Nodes whose block list misses them (e.g. a function exit) follow their block's first node.
        for (const auto& item : icfg)
        {
            const ICFGNode* node = item.second;
            if (entryOf_.count(node) || SVFUtil::isa<FunEntryICFGNode>(node) || !node->getFun())
                continue;
            const SVFBasicBlock* bb = node->getBB();
            if (bb && !bb->getICFGNodeList().empty() && bb->front() != node)
                entryOf_[node] = bb->front();
        }
    }

private:
    std::unordered_map<const ICFGNode*, const ICFGNode*> entryOf_;
    std::unordered_map<const ICFGNode*, Parents> parents_;
    std::size_t blocks_ = 0, cdEdges_ = 0, fakeExits_ = 0, missingEdges_ = 0;

    void buildFunction(ICFG& icfg, const FunObjVar* fun)
    {
        std::vector<const SVFBasicBlock*> bbs;
        std::unordered_map<const SVFBasicBlock*, int> index;
        for (auto it = fun->begin(); it != fun->end(); ++it)
        {
            const SVFBasicBlock* bb = it->second;
            if (bb->getICFGNodeList().empty())
                continue;
            index[bb] = static_cast<int>(bbs.size());
            bbs.push_back(bb);
        }
        const int n = static_cast<int>(bbs.size());
        if (n == 0)
            return;
        blocks_ += n;
        const int X = n; // virtual exit
        std::vector<std::vector<int>> succ(n + 1), pred(n + 1);
        for (int i = 0; i < n; ++i)
        {
            std::vector<int> out;
            for (const SVFBasicBlock* s : bbs[i]->getSuccessors())
            {
                const auto found = index.find(s);
                if (found == index.end())
                    continue;
                if (std::find(out.begin(), out.end(), found->second) == out.end())
                    out.push_back(found->second);
            }
            if (out.empty())
                out.push_back(X);
            succ[i] = out;
        }
        // Blocks that cannot reach X (infinite loops) get an edge to X.
        const auto reverseReach = [&]()
        {
            for (auto& p : pred)
                p.clear();
            for (int i = 0; i < n; ++i)
                for (int s : succ[i])
                    pred[s].push_back(i);
            std::vector<char> mark(n + 1, 0);
            std::vector<int> stack{X};
            mark[X] = 1;
            while (!stack.empty())
            {
                const int v = stack.back();
                stack.pop_back();
                for (int p : pred[v])
                    if (!mark[p])
                    {
                        mark[p] = 1;
                        stack.push_back(p);
                    }
            }
            return mark;
        };
        std::vector<char> mark = reverseReach();
        bool added = false;
        for (int i = 0; i < n; ++i)
            if (!mark[i])
            {
                succ[i].push_back(X);
                ++fakeExits_;
                added = true;
            }
        if (added)
            mark = reverseReach();
        // Post-dominators: dominators of the reverse graph rooted at X (Cooper, Harvey, Kennedy).
        std::vector<int> order;            // postorder of the reverse graph
        std::vector<int> number(n + 1, -1);
        {
            std::vector<std::pair<int, std::size_t>> stack{{X, 0}};
            std::vector<char> visited(n + 1, 0);
            visited[X] = 1;
            while (!stack.empty())
            {
                auto& [v, next] = stack.back();
                if (next < pred[v].size())
                {
                    const int w = pred[v][next++];
                    if (!visited[w])
                    {
                        visited[w] = 1;
                        stack.push_back({w, 0});
                    }
                }
                else
                {
                    number[v] = static_cast<int>(order.size());
                    order.push_back(v);
                    stack.pop_back();
                }
            }
        }
        std::vector<int> ipdom(n + 1, -1);
        ipdom[X] = X;
        const auto intersect = [&](int a, int b)
        {
            while (a != b)
            {
                while (number[a] < number[b])
                    a = ipdom[a];
                while (number[b] < number[a])
                    b = ipdom[b];
            }
            return a;
        };
        for (bool changed = true; changed;)
        {
            changed = false;
            for (auto it = order.rbegin(); it != order.rend(); ++it)
            {
                const int v = *it;
                if (v == X)
                    continue;
                int next = -1;
                for (int s : succ[v]) // predecessors in the reverse graph
                {
                    if (ipdom[s] == -1)
                        continue;
                    next = next == -1 ? s : intersect(s, next);
                }
                if (next != -1 && ipdom[v] != next)
                {
                    ipdom[v] = next;
                    changed = true;
                }
            }
        }
        // Block entries and entry-control (blocks post-dominating the entry block).
        for (int i = 0; i < n; ++i)
        {
            const ICFGNode* first = bbs[i]->front();
            for (const ICFGNode* node : bbs[i]->getICFGNodeList())
                if (node != first)
                    entryOf_[node] = first;
            parents_[first];
        }
        const auto entryIt = index.find(fun->getEntryBlock());
        if (entryIt != index.end())
            for (int v = entryIt->second; v != X && v != -1; v = ipdom[v])
            {
                parents_[bbs[v]->front()].fromEntry = true;
                if (ipdom[v] == v)
                    break;
            }
        // Control dependence (Ferrante et al.): for a real edge a -> s, every block from s up the
        // post-dominator tree to ipdom(a), exclusive, is CD on a -> s.
        for (int a = 0; a < n; ++a)
            for (int s : succ[a])
            {
                if (s == X || ipdom[a] == -1)
                    continue;
                const ICFGNode* branch = bbs[a]->back();
                if (const auto* call = SVFUtil::dyn_cast<CallICFGNode>(branch))
                    branch = call->getRetICFGNode();
                const ICFGEdge* edge = icfg.getICFGEdge(branch, bbs[s]->front(), ICFGEdge::IntraCF);
                const auto* intra = edge ? SVFUtil::dyn_cast<IntraCFGEdge>(edge) : nullptr;
                for (int v = s; v != ipdom[a] && v != X && v != -1; v = ipdom[v])
                {
                    if (!intra)
                    {
                        ++missingEdges_;
                        // No ICFG edge for this CFG edge: fall back to entry control (conservative).
                        parents_[bbs[v]->front()].fromEntry = true;
                        continue;
                    }
                    auto& list = parents_[bbs[v]->front()].edges;
                    if (std::find(list.begin(), list.end(), intra) == list.end())
                    {
                        list.push_back(intra);
                        ++cdEdges_;
                    }
                }
            }
    }
};

} // namespace SVF

#endif // SVF_AE_DEP_CONTROL_H
