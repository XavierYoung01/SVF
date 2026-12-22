//===- SparseObjGraph.h - Static packed Obj value-flow routes -------------===//

#ifndef INCLUDE_GRAPHS_SPARSEOBJGRAPH_H_
#define INCLUDE_GRAPHS_SPARSEOBJGRAPH_H_

#include <optional>
#include <functional>
#include "Graphs/ICFG.h"

#include <deque>
#include <map>
#include <memory>
#include <tuple>

namespace SVF
{

class PointerAnalysis;
class PAG;
class SVFG;
class SparseObjNode;
class CallICFGNode;

/// -ae-dep-order item 3 (owner model #6457, Reviewer #6467, PS #6492, Boss #6497/#6503): an object's lifetime and
/// allocation size are SSA variables of their own, separate from its contents. They travel on a second
/// SparseObjGraph built with MetaRoutes (option A); the content graph, the memory SSA and the SVFG are unchanged.
/// Set by FullSparseAbstractInterpretation under -ae-dep-order; it only enables the AE_DEP_EVENTS report and is
/// otherwise informational, since the meta graph is built only when the client asks for one.
extern bool DepLifetimeSizeRoutes;
/// -ae-dep-order (D-073, option 2 of Room #6675): bases that only pass a call skip it. Called once per call while the
/// content graph is built. Returns false if no base may pass this call; otherwise adds to `keep` the bases that
/// must still stop there (a capped call's write set). Empty (the default): every base stops at calls, as in v1.10.
extern std::function<bool(const CallICFGNode*, NodeBS& keep)> DepCallPass;
/// AE_WPO_A (D-0xx, owner 2026-12-23, Boss #7780 option A (b)): the WTO loop heads. While set, every loop head is a
/// stop for every base (as a call is), so a route that goes around a loop stops at its head and no node in the loop
/// reads a later node's memory except through the head. Set before the graphs are built, cleared after.
extern const Set<const ICFGNode*>* LoopHeadStops;

/// The free-model functions (AbsExtAPI's sse_free); one list for the AE model and the route build.
const std::vector<std::string>& freeModelFunctions();
/// A call whose direct callee, or one of whose Andersen callees, is a free-model function.
bool isFreeModelCall(const CallICFGNode* call, PointerAnalysis& pta);
/// S = F u V. F: the bases of pts(arg 0) at every free-model call. V: the variable-size bases (the test of
/// AbstractInterpretation::recordAllocationSize: not constant byte size, not black hole, not a function).
NodeBS depLifetimeSizeBases(const PAG& pag, PointerAnalysis& pta);
/// The base ids of pts(var), without null and black hole.
NodeBS depPtsBases(const PAG& pag, PointerAnalysis& pta, NodeID var);
/// Counts for the one-line AE_DEP_EVENTS report of the meta graph: (node, base) event pairs per kind, and the
/// sizes of the per-function meta summaries (mod: frees and allocations, ref: reads) after the call-graph closure.
struct DepRouteCounts
{
    std::size_t e1 = 0, e2 = 0, e3 = 0, e4 = 0, modAdded = 0, refAdded = 0;
};
/// Tag for the meta-route constructor.
struct MetaRoutes {};
extern DepRouteCounts depRouteCounts;

typedef GenericEdge<SparseObjNode> GenericSparseObjEdgeTy;

/// An edge carries a set of packed base Objs from the source ICFG location to
/// the target ICFG location. The set (label) is interned: edges routing the
/// same bases share one NodeBS.
class SparseObjEdge : public GenericSparseObjEdgeTy
{
public:
    SparseObjEdge(SparseObjNode* source, SparseObjNode* target,
                  const NodeBS* bases)
        : GenericSparseObjEdgeTy(source, target, 0), bases(bases) {}

    /// Base Obj IDs routed over this edge; each base carries all its fields.
    const NodeBS& getBases() const
    {
        return *bases;
    }
    std::string toString() const;

private:
    friend class SparseObjGraph;
    const NodeBS* bases;
};

typedef GenericNode<SparseObjNode, SparseObjEdge> GenericSparseObjNodeTy;

/// A normal node is one ICFG location, shared by every packed Obj that stops
/// there. A non-null branch marks the node of one outgoing branch edge; its
/// location remains the branch's ICFG node, and AE refines the source state
/// once per branch edge before reading the bases of each outgoing edge.
class SparseObjNode : public GenericSparseObjNodeTy
{
public:
    SparseObjNode(NodeID id, const ICFGNode* location,
                  const IntraCFGEdge* branch)
        : GenericSparseObjNodeTy(id, OtherKd), location(location),
          branch(branch) {}

    const ICFGNode* location;
    const IntraCFGEdge* branch;

    const ICFGNode* getICFGNode() const
    {
        return location;
    }
    std::string toString() const;
};

typedef GenericGraph<SparseObjNode, SparseObjEdge> GenericSparseObjGraphTy;

/// Prebuild Obj routes from SVFG object information and ICFG order.
/// Fields and array elements of the same base are packed on one route:
///   D: a[0] = 1;  S: a[1] = 7;  N: use(a[0]);
/// Program order gives D -> S -> N, rather than two independent packed inputs
/// from D and S. Bases that share a route segment share one labeled edge:
///   S1: *p = 1 (p -> {a,b});  S2: *q = 2 (q -> {a,b})
/// gives one edge S1 -{a,b}-> S2. A branch edge gets one node, but the graph
/// neither computes nor stores intervals; clients check feasibility and
/// refine values.
class SparseObjGraph : public GenericSparseObjGraphTy
{
public:
    typedef SparseObjNode Node;
    typedef SparseObjEdge Edge;

    /// Construction uses static graphs and points-to results, not AE state.
    /// With passBranches (-ae-sparse-routes), a base passes a conditional
    /// branch that cannot refine it instead of stopping there; see Arrivals.
    /// loopExits: nodes with an edge out of their innermost loop (the
    /// caller's WTO); they stay stops for every base, as in v2.2.
    SparseObjGraph(const SVFG& svfg, ICFG& icfg,
                   PointerAnalysis& pta, const PAG& pag,
                   bool passBranches = false,
                   Set<const ICFGNode*> loopExits = {});

    /// The meta graph (-ae-dep-order item 3): routes for the lifetime and allocation size of the bases in
    /// S = F u V, built from static points-to only (no SVFG, no memory SSA). Per base:
    ///   defs: its AddrStmts (allocation: size and lifetime), free-model calls on it (e1), external calls on it;
    ///   uses: GEPs (e3), loads and stores (accesses), external calls (e4) on it;
    ///   calls: call -> callee entry for a base in the callee's meta mod or ref (closed over the call graph),
    ///   callee exit -> return site for a base in its meta mod; other bases bypass the call.
    /// Branches never refine a meta base. getInputs(node) gives the lifetime/size inputs at node.
    SparseObjGraph(MetaRoutes, ICFG& icfg, PointerAnalysis& pta, const PAG& pag,
                   bool passBranches = false, Set<const ICFGNode*> loopExits = {});
    bool isMeta() const
    {
        return meta;
    }

    /// For a route edge whose bases may have passed a conditional branch
    /// without stopping: the bases that also arrive on a path with no passed
    /// branch (direct), and, per branch edge passed, the bases that arrive
    /// after passing it. A segment passes at most one branch; a walk that
    /// passed one stops every base at the next branch, as v2.2 does. A passed
    /// base counts at the target only if it is direct or one of its passed
    /// edges is feasible at its branch, which is the test v2.2 applies to the
    /// route leaving that branch (review.md J1).
    struct Arrivals
    {
        NodeBS direct;
        Map<const IntraCFGEdge*, NodeBS> passed;
    };
    /// nullptr when no base of the edge passed a branch.
    const Arrivals* getArrivals(const Edge* edge) const;
    bool passesBranches() const
    {
        return passBranches;
    }
    ~SparseObjGraph() override;
    SparseObjGraph(const SparseObjGraph&) = delete;
    SparseObjGraph& operator=(const SparseObjGraph&) = delete;

    /// Return incoming edges at this ICFG location for client-side value flow.
    const std::vector<const Edge*>& getInputs(const ICFGNode* node) const;
    /// Describe the static nodes and edges as text, without AE values.
    std::string toString() const;
    /// Write a DOT graph to <file>.dot through GraphPrinter.
    void dump(const std::string& file);

    const PAG& getPAG() const
    {
        return pag;
    }

    /// D-073 option 2: the bases that stop at this call when others pass it, or nullptr when none pass it.
    const NodeBS* passKeep(const CallICFGNode* call) const
    {
        const auto found = callPass.find(call);
        return found != callPass.end() && found->second ? &*found->second : nullptr;
    }

private:
    typedef std::pair<const ICFGNode*, const IntraCFGEdge*> NodeKey;
    typedef std::pair<NodeKey, NodeKey> EdgeKey;
    /// Orders route keys by ICFG ids, so finalize numbers route nodes and
    /// fills each input list in id order, not heap-address order
    /// (determinism, DET.md §3 static-id check). A branch edge sorts by the
    /// key GEdgeCmp uses for out-edge sets: (flag, src id, dst id).
    struct EdgeKeyLess
    {
        static std::tuple<NodeID, bool, u64_t, NodeID, NodeID> key(const NodeKey& k)
        {
            const IntraCFGEdge* b = k.second;
            return {k.first->getId(), b != nullptr, b ? b->getEdgeKindWithoutMask() : 0,
                    b ? b->getSrcID() : 0, b ? b->getDstID() : 0};
        }
        bool operator()(const EdgeKey& a, const EdgeKey& b) const
        {
            const auto ka = key(a.first), kb = key(b.first);
            if (ka != kb)
                return ka < kb;
            return key(a.second) < key(b.second);
        }
    };

    bool isBranch(const ICFGNode* node) const;
    bool isControlBoundary(const ICFGNode* node) const;
    /// Bases the branch at `node` may refine on any of its edges: the
    /// points-to targets of the load behind a cmp operand (directly or through
    /// one copy) or behind a switch value, as collectBranchRefinement finds it.
    const NodeBS& getRefinable(const ICFGNode* node);
    /// Note that `bases` arrive at `target` on the route from (source, branch),
    /// through predecessor `from`, after passing a branch iff `passed`.
    void noteArrival(const NodeBS& bases, const ICFGNode* source,
                     const ICFGNode* target, const IntraCFGEdge* branch,
                     const IntraCFGEdge* passedEdge);
    /// Record that `bases` travel from source (via branch, if non-null) to
    /// target. Labels accumulate in routeLabels and become edges in finalize.
    void addRoute(const NodeBS& bases, const ICFGNode* source,
                  const ICFGNode* target, const IntraCFGEdge* branch);
    void addRoute(NodeID base, const ICFGNode* source,
                  const ICFGNode* target, const IntraCFGEdge* branch);
    /// Walk one function once, carrying base sets instead of one base.
    /// funEvents: the entries of eventsAt in `fun`, in eventsAt's iteration order.
    void connectFunction(const FunObjVar* fun, const NodeBS& funBases,
                         const Map<const ICFGNode*, NodeBS>& eventsAt,
                         const std::vector<std::pair<const ICFGNode*, const NodeBS*>>& funEvents);
    /// Queue `bases` to start a route segment at `node`, skipping bases
    /// already processed there.
    void addSource(const ICFGNode* node, const NodeBS& bases);
    /// Route the bases that no callee returns from the call to its return site.
    void connectCallBypass(const CallICFGNode* call, const NodeBS& bases);
    /// Follow ordinary ICFG nodes from `start` until each base reaches its
    /// next event or a control boundary.
    void connectSegment(const FunObjVar* fun, const ICFGNode* source,
                        const ICFGNode* start, const IntraCFGEdge* branch,
                        const NodeBS& bases,
                        const Map<const ICFGNode*, NodeBS>& eventsAt);
    static const NodeBS& getEvents(const Map<const ICFGNode*, NodeBS>& eventsAt,
                                   const ICFGNode* node);
    Node* getOrCreateNode(const ICFGNode* location, const IntraCFGEdge* branch);
    /// Index the events, connect globals and walk every function (both constructors).
    void connectEvents(const Map<NodeID, Set<const ICFGNode*>>& eventsByBase);
    const NodeBS* intern(const NodeBS& bases);
    void finalize();

    ICFG& icfg;
    const PAG& pag;
    PointerAnalysis& pta;
    bool passBranches;
    bool meta = false;
    Set<const ICFGNode*> loopExits;
    Map<const ICFGNode*, NodeBS> refinable;
    std::map<EdgeKey, Arrivals, EdgeKeyLess> arrivalLabels;
    Map<const Edge*, Arrivals> arrivals;
    Map<NodeKey, Node*> nodes;
    std::map<EdgeKey, NodeBS, EdgeKeyLess> routeLabels;
    Map<const ICFGNode*, std::vector<const Edge*>> inputs;
    /// Interned labels, bucketed by hash.
    Map<u64_t, std::vector<std::unique_ptr<NodeBS>>> labels;
    /// Bases with a callee-output to caller-return SVFG edge. The second map
    /// distinguishes callees when deciding whether a multi-target call bypasses.
    Map<const ICFGNode*, NodeBS> returnedGroups;
    /// D-073 option 2: per call, the bases that must still stop there (nullopt: none may pass).
    Map<const CallICFGNode*, std::optional<NodeBS>> callPass;
    Map<const ICFGNode*, Map<const FunObjVar*, NodeBS>> returnedGroupsByCallee;

    /// Worklist of connectFunction for the function being connected.
    Map<const ICFGNode*, NodeBS> doneSources;
    Map<const ICFGNode*, NodeBS> pendingSources;
    std::deque<const ICFGNode*> sourceWorklist;
};

} // namespace SVF

namespace SVF
{

template<>
struct GenericGraphTraits<SparseObjNode*>
    : public GenericGraphTraits<GenericNode<SparseObjNode, SparseObjEdge>*>
{
};

template<>
struct GenericGraphTraits<Inverse<SparseObjNode*>>
    : public GenericGraphTraits<Inverse<GenericNode<SparseObjNode, SparseObjEdge>*>>
{
};

template<>
struct GenericGraphTraits<SparseObjGraph*>
    : public GenericGraphTraits<GenericGraph<SparseObjNode, SparseObjEdge>*>
{
    typedef SparseObjNode* NodeRef;
};

} // namespace SVF

#endif
