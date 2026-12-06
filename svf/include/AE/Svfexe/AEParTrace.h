//===- AEParTrace.h -- Work/span trace of the sequential AE fixpoint -----===//
// SPDX-License-Identifier: AGPL-3.0-or-later
//
// Measurement only (E-150, Paper 2). With AE_PAR_TRACE set, the sequential
// fixpoint is cut into events: maximal runs of time owned by one ICFG node
// (merge, transfer, cycle-head widening, memoization probe). Each event records
// the nodes whose values it reads. Two dependence models give two spans:
//  - data: reads of SSA definitions, memory routes, pack versions, and the
//    event's own earlier visit in the same function activation;
//  - control: data plus every ICFG predecessor whose state a merge reads.
// Reads resolve to the reading activation (per-activation storage): a node of
// the current function resolves to its event in the current activation, a
// node of a caller to the caller's activation, and a node of a returned callee
// or a global to its latest event. The earlier node-keyed resolution is kept
// as the "any" model for comparison.
//
// With AE_PAR_INTRA also set, regions inside an event (memory merge across
// objects, pack merges, pack transfers, pack widening, strlen scans) time
// their independent units. The span is recomputed over the same trace with
// each event's cost replaced by its intra-node span.
// work / span bounds the speedup of any schedule that replays the same events
// with per-activation storage. Nothing changes when AE_PAR_TRACE is unset.
#ifndef SVF_AE_PAR_TRACE_H
#define SVF_AE_PAR_TRACE_H

#include <cstdint>

namespace SVF
{
class ICFGNode;
class ICFG;
class FunObjVar;

namespace partrace
{
bool enabled();
enum Kind : unsigned { Merge = 0, Node = 1, Cycle = 2, Probe = 3, KindCount = 4 };

void beginFixpoint(const ICFG* icfg);
void endFixpoint();
void enterFunction(const FunObjVar* fun);
void enterCycle();
void leaveCycle();
void leaveFunction();
void push(const ICFGNode* node, Kind kind);
void pop();
/// What a data read is, for the AE_PAR_DUMP event graph.
/// Guard: reads that decide or refine a branch edge; PackPhi: reads that
/// compute a pack phi or a pack edge version; Memo: reads of a memoization probe;
/// HeadSnap: a cycle head snapshot of every pack that reaches the head.
enum ReadClass : unsigned { Ssa = 0, Mem = 1, Copy = 2, Head = 3, Pack = 4, Guard = 5, PackPhi = 6, Memo = 7, HeadSnap = 8 };
/// The current event reads a value defined at node (detail: a pack version).
void read(const ICFGNode* node, ReadClass cls = Ssa, std::uint32_t detail = 0xffffffffu);
/// The current event reads node's state for reachability or lifetimes.
void readControl(const ICFGNode* node);
/// The current event also (re)defines node's state.
void write(const ICFGNode* node);
/// A covered (memoized) component reuses node's state from its latest event
/// in any activation; the current event then defines it for this activation.
void adopt(const ICFGNode* node);
/// Phase marks relative to process start, printed with the report.
void mark(const char* name);
void report();

/// Data reads inside the scope get class cls (when active).
class ClassScope
{
public:
    explicit ClassScope(ReadClass cls, bool active = true);
    ~ClassScope();
    ClassScope(const ClassScope&) = delete;
    ClassScope& operator=(const ClassScope&) = delete;

private:
    bool on_;
    int previous_ = -1;
};

class Scope
{
public:
    Scope(const ICFGNode* node, Kind kind) : on_(enabled())
    {
        if (on_)
            push(node, kind);
    }
    ~Scope()
    {
        if (on_)
            pop();
    }
    Scope(const Scope&) = delete;
    Scope& operator=(const Scope&) = delete;

private:
    bool on_;
};

/// Intra-node regions (AE_PAR_INTRA). A region is a fork-join piece of one
/// event; units with distinct groups are independent, units of one group run
/// in order, and phase() is a barrier. Time outside units is serial. A region
/// opened inside a unit of another region nests one level and shortens that
/// unit; deeper nesting is counted and ignored (kept serial).
enum Region : unsigned
{
    MemMerge = 0,
    PackMerge = 1,
    PackStmt = 2,
    PackCycle = 3,
    Strlen = 4,
    NodeStmts = 5,
    RegionCount = 6
};
bool intraEnabled();
bool regionBegin(Region region);
void regionEnd();
void phase();
bool unitBegin(std::uint64_t group);
void unitEnd();

class RegionScope
{
public:
    explicit RegionScope(Region region) : on_(intraEnabled() && regionBegin(region)) {}
    ~RegionScope()
    {
        if (on_)
            regionEnd();
    }
    RegionScope(const RegionScope&) = delete;
    RegionScope& operator=(const RegionScope&) = delete;

private:
    bool on_;
};

class UnitScope
{
public:
    explicit UnitScope(std::uint64_t group) : on_(intraEnabled() && unitBegin(group)) {}
    ~UnitScope()
    {
        if (on_)
            unitEnd();
    }
    UnitScope(const UnitScope&) = delete;
    UnitScope& operator=(const UnitScope&) = delete;

private:
    bool on_;
};
} // namespace partrace
} // namespace SVF
#endif
