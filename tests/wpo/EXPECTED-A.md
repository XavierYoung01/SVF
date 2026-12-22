# Option A under AE_WPO_A=1 (owner 2026-12-23, Boss #7780): predictions, written before the first run

Binary ps21 (research/memo-input-key + A, uncommitted at the time of writing). Paper flag set: run.sh flags, key on,
in-flight wait, spare, indirect targets, facet reuse; T1. Each case runs with A off and on, with AE_WPO_CHECK.

| case | A off (as ps18) | A on: W5 violations | A on: rows | A on: visits |
|---|---|---|---|---|
| twophi | phi 2, route 1 | 0 (phi 2 listed as phi_via_snapshot) | identical | equal or up to one more pass |
| dowhile | control 2, route 3, control operand 1 | 0 | identical | equal or +1 pass |
| irred | route 4, side entry 1 | 0 | identical | equal or +1 pass |
| memloop | route 2 | 0 | identical (memory now widened at the head; tiny bounds stay exact after narrowing) | equal or +1 pass |
| listwalk, chain, chainreg, chain12 | May rows | 0 | the same May rows | equal or more |

Why: (b) a loop head stops every route, so every memory read from later in a loop comes through a head; (c′) a
block's first node reads a later branch's edge from the carrying head's bit; (a) phi reads stay, carried by the snapshot.
Values per pass are those of the previous pass in both versions, except that (c′) evaluates the edge on the previous
pass's operands also where the reader used to see this pass's; and memory at a head is now widened and narrowed.

## Outcome (2026-12-23, ps21; ps22 = ps21 + the print-only `bits_kept_going` counter)

Scripts: `tinyA.sh` (tiny cases), `wa.sh` (regress + five programs, T1/T8), `kg.sh` (counter run). Raw output in
`parallel-dep-20261207/dep-order/det/memokey-ps/{wpo/A,wa,wa/kg}`.

**Tiny cases (T1).** All predictions held. W5 violations with A off → on: twophi 3 → 0 (2 phi reads now listed as
phi_via_snapshot), dowhile 6 → 0, irred 4 → 0, memloop 2 → 0, listwalk 2 → 0, chain 2 → 0, chainreg 3 → 0
(2 phi_via_snapshot), chain12 2 → 0. Rows identical and visits equal in every case (no extra pass anywhere).

**Regress.** All 13 modes, paper flag set + facet: 1,548 ledgers, 0 differing from fr1 (A off). Every log carries the
AE_WPO_A line.

**Five programs** (W5 checker with A on: 0 violations on all five; rows identical to A off at T1 and T8;
T8 identical to T1):

| program | carried edges | heads with bits | route-stop heads | T1 visits, A off → on | bits_kept_going | lookups |
|---|---|---|---|---|---|---|
| e2ps | 114 | 19 | 19 | 17,059 → 17,337 (+1.6%) | 0 | 0 |
| panel | 11 | 1 | 23 | 26,168 → 26,168 | – | 0 |
| barcode | 68 | 62 | 62 | 63,199 → 64,610 (+2.2%) | 0 | 0 |
| udlfb | 11 | 1 | 24 | 42,192 → 42,198 | 0 | 0 |
| e2fsck (k=4) | 146 | 39 | 240 | 153,221 → 153,689 (+0.3%) | 0 | 0 |

Missed prediction: I expected the carried bits to be read (lookups > 0) on the programs. They never are. Every block
whose first node has a backward control parent also has a forward one (fromEntry, or the branch that leads into the
loop), and depReached answers from that parent first. This follows from the structure: the reader post-dominates the
target of the carried edge, so it shares the control parents by which the loop is entered, and those are live whenever
the loop runs. The bits still enter the loop's stop test, and `bits_kept_going=0` shows they never kept a loop running.
(a) changes no engine code. So the small visit increase comes from (b): memory now passes through the loop head's
merge and widening, which costs a few more body passes in some loops; no row changes.
