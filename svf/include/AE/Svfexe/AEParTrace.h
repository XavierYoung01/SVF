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
// work / span bounds the speedup of any schedule that replays the same events
// with per-activation storage. Nothing changes when AE_PAR_TRACE is unset.
#ifndef SVF_AE_PAR_TRACE_H
#define SVF_AE_PAR_TRACE_H

namespace SVF
{
class ICFGNode;
class ICFG;

namespace partrace
{
bool enabled();
enum Kind : unsigned { Merge = 0, Node = 1, Cycle = 2, Probe = 3, KindCount = 4 };

void beginFixpoint(const ICFG* icfg);
void endFixpoint();
void enterFunction();
void enterCycle();
void leaveCycle();
void leaveFunction();
void push(const ICFGNode* node, Kind kind);
void pop();
/// The current event reads a value defined at node.
void read(const ICFGNode* node);
/// The current event reads node's state for reachability or lifetimes.
void readControl(const ICFGNode* node);
/// The current event also (re)defines node's state.
void write(const ICFGNode* node);
/// Phase marks relative to process start, printed with the report.
void mark(const char* name);
void report();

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
} // namespace partrace
} // namespace SVF
#endif
