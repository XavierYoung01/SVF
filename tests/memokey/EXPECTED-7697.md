# Boss #7697: predictions before each run (PS, 2026-12-22)

## Item 3: why the second thread idles at T2 (written 22:20, before the CSE probe memokey-idle-ps)

Hypothesis, from the code and a Mac smoke test (load 37, so shares only): the own-DAG wait in `pre::run` (Boss #5469).
A thread that runs a DAG takes its first root itself and pushes the rest; at T2 the one worker takes the pushed root.
When that root is the long task (main's loop), the owner finishes its short task and sleeps until its DAG is done.
It may run only its own DAG's tasks, so it cannot take the tasks the worker's nested DAGs push. One thread works.
Mac smoke test, panel off T2: the owner slept 2.08 s of a 2.09 s phase in one sleep; worker idle 0.006 s.

Predictions for CSE, key on + wait on, AE_PRE_IDLE=1, one repeat:
- barcode, panel, e2fsck at T2: own_wait_slept_s is 70–100% of phase_s; worker_idle_s under 5% of phase_s;
  own_wait_slept_others_queued_s within 10% of own_wait_slept_s.
- udlfb at T2 (T1/T2 = 1.47): own_wait_slept_s under 50% of phase_s.
- At T8 the summed own-wait sleep is 1–3 thread-equivalents (sum ÷ phase), because each level whose long task
  was taken by another thread parks its owner.
- AE_PRE_IDLE costs under 2% of phase (i1 vs k1, i2 vs k2).
- So the cause is not item 1's (serial indirect targets). It is the same family as item 2: a thread parked in a wait
  that may not take other DAGs' tasks. A spare worker per parked thread would cover both waits.

### Item 3 outcome (CSE memokey-idle-ps, job 102373, gx08, binary ae-76ca6843, one repeat; all ledgers equal k1)

Share of phase_s the owner thread slept in own-DAG waits at T2 (own_wait_slept_s / phase_s), and in-flight sleep:

| program | flag | own-DAG wait at T2 | in-flight sleep at T2 | T2 phase vs T1 |
|---|---|---|---|---|
| panel | off / i011 | 98% / 98% | 0 / 0 | 0.51 vs 0.50 / 0.44 vs 0.42 |
| e2fsck | off | 96% (225 sleeps) | 0 | 73.4 vs 73.7 |
| udlfb | off / i011 | 2% / 100% | 0.49 s / 0 | 1.97 vs 2.71 / 4.99 vs 4.80 |
| barcode | off / i011 | 1% / 5% | 3.55 s (90%) / 2.58 s (89%) | 3.95 vs 3.77 / 2.90 vs 2.82 |
| e2ps | off / i011 | 54% / 33% | 0 / 0 | 0.67 vs 0.71 / 0.41 vs 0.45 |

- Confirmed for panel and e2fsck: the owner sleeps through the phase while the one worker runs the long root task;
  worker_idle_s is under 2% of phase. udlfb I011 shows the race: k2 (no counters) 3.77 s, i2 4.99 s; which thread
  takes the long task decides whether T2 gains.
- Missed for barcode: its idle second thread is the in-flight wait (90% of phase), item 2's case, not own-DAG waits.
- Missed for udlfb off (2%, as predicted) vs I011 (100%): same race as above.
- The cause is not item 1's. Both waits park a thread that may not take other DAGs' tasks; a spare worker while a
  thread is parked (item 2) covers both. AE_PRE_IDLE cost: i1 vs k1 within 1% on the four small programs; e2fsck
  i1 73.7 vs k1 71.9 (another job of ours shared the node from about 22:29).

## Item 1: indirect-call targets as sibling tasks (AE_PRE_INDIRECT=1; written 22:45, before the first tiny run)

Code (uncommitted at the time of writing): prepare builds one list per multi-target indirect call, target j's sets
being its part of the call's sets (an overlay callee's trimmed sets plus the site's entry reads, else its closure);
handleFunCall runs the list with each task installing the call's activation, call string and the target's keys.

Tiny cases (tiny/ind_*.c, mem2reg), key on + wait on, flags off and AE_I011=1; t1 flag off is the reference;
t1, t2 and t8 with AE_PRE_INDIRECT=1 and AE_PRE_STRESS=100 (10 runs each at t2/t8); t8 old key once:
- ind_disjoint: 1 list, 3 targets, 0 edges. ind_overlap: 1 list, 3 targets, 0 edges (writes to g sit in overlay
  frames). ind_rec: 1 list, 3 targets, 1 edge (fr before fs: fs reaches fr's shared slots), longest 2.
- AE_PRE_INDIRECT_RUNS calls >= 1 in every run with the flag; every ledger identical to the t1 flag-off reference.
- No hang, no AE_OVL abort ("frame ... reached with another call string") and no strict abort.

Programs (Mac first, counts only; then CSE times):
- barcode: Barcode_Encode's calls 6806/6868 (24 targets) become lists with few edges; T1/T8 rises from 1.13-1.15
  towards 2-3 (not the full 4.3: the encoders share helpers with shared slots or field-set keys, and the other
  limits stay). e2fsck: e2fsck_run's call 7699 (6 pass functions) has edges between passes that share recursive or
  root functions; T1/T8 1.39 -> 1.5-1.7. panel: +0-10%. udlfb, e2ps: unchanged (no multi-target call on the path).
- Ledgers identical with the flag on and off, at every thread count, under both flags.

### Item 1 tiny outcome (Mac, binary ae-memokey-ps11 = working tree after 1075d388)

- ind_disjoint: 1 list, 3 targets, 0 edges; ind_overlap: 1 list, 3 targets, 0 edges. As predicted.
  46 ledgers each (t1 ref, t1, 10 x t2, 10 x t8, t8 old key; both flags), all identical to the reference; runs=1.
- ind_rec missed: no list. Under the paper flags (-ae-recursive-top=on, D-076) a call that may reach a recursive
  callee outside its own SCC is capped as a whole and runs no target, so recursion never runs inside a target list.
  Rerun with -ae-recursive-top=off (run-rectop.sh): 1 list, 3 targets, 1 edge (fr before fs), longest 2, as
  predicted; 46 ledgers identical.

### Item 1 program outcome (Mac, ps11, ledgers and counts only)

All ledgers identical to the t1 reference with the flag at t1 and t8, flag off and AE_I011=1 (barcode, panel, udlfb,
e2ps; e2fsck pending). Lists: barcode 6 (93 targets, 0 edges; Barcode_Encode 6806/6868 with 24 targets each), panel
25 (75 targets, 0 edges), udlfb and e2ps 0. Edges were 0 everywhere, against my guess of "few".

## Item 2: spare worker while a thread is parked (AE_PRE_SPARE=1; written 22:46, before any timing)

Rule (Boss #7714): at most n threads run at once; a spare starts only to take a parked thread's slot, while tasks
are queued and no worker waits for work; a woken parked thread takes a slot back first. New print-only line
AE_PRE_SPARE: peak_threads, peak_running, running_avg (running threads integrated over the phase), spares, parks,
slot waits.

Checks done before timing (Mac, ps12): 6 tiny cases (fl_sib/nest/rec/root, ind_disjoint/overlap) x 2 flags x 31
runs: 372 runs rc=0, no hang, every ledger identical to t1; peak_running <= n in every run. Regress with
AE_PRE_SPARE=1 AE_PRE_INDIRECT=1 (key on, wait on): 1,548 ledgers byte-identical to m5fl, and to m5fli011 with
AE_I011=1.

Predictions for CSE (key on + wait on; p = spare, x = indirect, b = both):
- peak_running <= n in every run; peak_threads n + 1 to n + 30.
- T2: panel and e2fsck T1/T2 from 0.99 to 1.3-1.6; barcode 0.96 to 1.1-1.3; udlfb off unchanged (1.47).
- T8: udlfb T1/T8 1.72 -> 2.2-2.8 (its in-flight sleep was 33-45% of thread time); panel 1.63 -> 1.8-2.2;
  barcode 1.13 -> 1.2-1.4 with p alone, 2-3 with b; e2fsck 1.39 -> 1.45-1.6 with p, 1.5-1.8 with b; e2ps +0-10%.
- running_avg at T8 rises by 1-3 threads with p; parked shares (own-DAG, in-flight) about unchanged, because
  threads still park; what changes is that their slots are used.
- Ledgers identical across all arms.

## Item 4: lifetime/size routes on a second thread (AE_ROUTES_META_THREAD=1; written 22:52, before any code)

Plan: compute the loop exits first (they read only the WTO), then build the lifetime/size (meta) route graph on a
second thread while the main thread builds memory SSA, the value-flow graph and the content routes; join before
the D-076 check. The meta graph reads points-to, the call graph and its SCCs, ICFG statements and edges. All are
plain lookups except `getPts`, which does `ptsMap[var]` and inserts a key on a miss (both the persistent and the
mutable points-to tables). So before the thread starts, the main thread touches `getPts` once for every SVFIR
node (`prefill`); after that both threads only find existing keys. The value-flow build appends value-flow nodes
to ICFG nodes, a field the meta graph never reads. `DepCallPass` is set while the meta thread runs; the meta graph
tests `!meta` before reading it.

Predictions:
- Ledgers identical to the flag off in every regress mode and on all five programs, flag off and AE_I011=1.
- TSan (CSE, four small programs and e2fsck): no report with prefill. With prefill off (control,
  AE_ROUTES_META_PREFILL=0) TSan reports the `ptsMap` insert race, unless every key happens to exist already.
- e2fsck routes_s on CSE 10.2 -> 6.6-7.6 s (meta graph 36% of setup on the Mac; contention for memory costs a
  few percent; prefill under 0.2 s). The main thread is the longer side (value-flow + content routes, 64% of
  setup), so the join waits close to 0.
- Small programs: routes_s falls by 20-35% (their meta share is not measured yet; guess 25-40%).
- Phase time and visits unchanged (setup only).

### Item 4 checks (Mac, ps14 = working tree after cb08b433; ledgers only, Mac times are hints)
- Regress with AE_ROUTES_META_THREAD=1 on top of key, wait, spare and indirect: 1,548 ledgers byte-identical to
  m6sx, and to m6sxi011 with AE_I011=1.
- Five programs, flag off and AE_I011=1, at 1 and 8 threads: every ledger identical to the run without the flag.
- prefill_s 0.000-0.003; join_wait_s 0.000 everywhere (the main thread is always the longer side, as predicted).
- meta_s on the small programs is 0.003-0.09 s, and their routes_s is only 0.03-0.26 s, so item 4 matters only on
  e2fsck. Mac e2fsck (load 5-10): routes_s 5.59 -> 4.47 s, with the value-flow and content builds slower while the
  meta thread runs (1.30 -> 1.67 s and 2.41 -> 2.80 s).

## Barcode b8 extra visits (written 23:22, before the reproducer runs)

CSE memokey-sx-ps-b: only barcode, and only with indirect targets as tasks, shows `skip_ancestor` > 0 (5-13 per
repeat), with misses 194 -> 198-201 (off), 327 -> 330-332 (i011), and visits 1.16-1.29x T1 at b8. Cause read from
the code: the in-flight test calls a running run an ancestor when its call string is a prefix of the caller's.
Sibling targets of one indirect call all have the indirect call's string, so a target W calling a sibling target
H with H's input sees H as its ancestor and re-runs it. Fix: the in-flight record keeps the owner's activation id
(already pushed when the probe runs); ancestor = that id is on the caller's activation stack.

Predictions, tiny/ind_sib.c (targets H and W, W calls H with the same input), 20 stress runs per thread count:
- ps14 (prefix test): some t2/t8 runs show skip_ancestor=1 and one more miss than t1; ledgers equal.
- fixed binary: skip_ancestor=0 in every run, misses equal to t1 in every run; ledgers equal.
- barcode b8 (Mac counts): skip_ancestor 0, misses 194 / 327, visits within 1.05x T1.

### Outcome (Mac, ps14 = prefix test, ps15 = activation test)
- ind_sib, 20 stress runs per thread count and flag: ps14 re-ran H in 79 of 80 runs (misses 3 against 2 at t1,
  skip_ancestor=1); ps15 waited in all 80 (misses 2, skip_ancestor=0, wait_hits=1). Ledgers equal throughout.
- Regress with every new flag on (key, wait, spare, indirect, routes thread): 1,548 ledgers byte-identical to m6sx
  and to m6sxi011.
- barcode b8, 5 runs per flag: misses 194 / 327 as at t1, skip_ancestor 0, ledgers equal. Visits 1.06-1.08x T1
  (before: 1.16-1.29x), so the prediction "within 1.05x" missed. The rest comes with +67 hits and +62 body runs
  (dags 905 against 828, of which 15 are the target lists) at the same misses: callers' loops run more passes.
  Not traced; a guess is the parked stale-exit difference (a hit's stored exit can carry a few more top cells than
  a fresh run's, so the order of hits and fresh runs can change a caller's loop passes without moving a row).
- panel b8: misses 297 / 371 as at t1, skip_ancestor 0, visits 1.03-1.04x.

## Boss #7735 item 2: where barcode's leftover b8 visits come from (written 23:45, before the runs)

Counts only (Mac, ps16 = 266b05ac + AE_VISIT_COUNTS usable at n threads). barcode off, t1 against b8 x3.
Hypothesis (Boss): the parked stale-exit cells. A memo hit hands the caller the stored exit, which can hold a few
more top-valued cells than a fresh run of the same input. At t1 a fixed set of calls run fresh and the rest hit;
at b8 the thread that registers first runs fresh and the others wait and hit, so some callers that ran fresh at
t1 now take the stored exit, and their loops can need more passes.
Predictions:
- The extra visits sit in a few functions whose loops call memoized callees (Barcode_Encode's loop and the
  encoders), and the callees' own visits do not grow.
- At t1 in check mode (AE_EXACT_MEMO_CHECK=1), the callees whose hits differ from a fresh run are callees of those
  loops.

### First outcome and the next test (written 23:52)
- The extra b8 visits sit inside the indirect call's targets (Barcode_ean_encode +5-10%, i25 +15%, cbr +9-13%,
  Barcode_128_make_array +17-26%, the 128 encoders), not in Barcode_Encode's loop. Misses equal t1, so the same
  bodies run more passes. First prediction half right (the encoders, yes; the caller's loop, no).
- t1 check mode: 8,277 hits re-run, 4,457 differ, all in side tables: memo contexts 213, support 4,244, states 0.
  So the stored exits carry no extra top cells on barcode; the parked stale-cell finding does not apply as stated.
Next test (counts only, barcode off, t1 against b8 x3): if order-dependent side tables steer the component memo,
then with the component memo off (-ae-component-memo=false) b8/t1 visits fall to 1.00-1.01; with the exact memo
off (AE_EXACT_MEMO=0) also 1.00-1.01. If either stays near 1.07, the cause is elsewhere.

### Outcome (Mac, ps16, barcode off, counts; every b8 ledger equal to its t1)
| run | t1 visits | b8 visits (3 runs) | b8 / t1 |
|---|---|---|---|
| as measured (key, wait) | 62,870 | 67,270-67,330 | 1.07 |
| component memo off | 65,484 | 70,048-70,326 | 1.07 |
| exact memo off | 437,762 | 508,029-508,486 | 1.16 |
Both predictions missed: neither memo explains the excess. With no exact memo at all it grows, so it is not the
stale-exit difference and not order-dependent side tables. It comes from running the targets' activations at the
same time; the growth is again inside the encoders and their helpers (width_of_partial, Barcode_a_or_b).
Not traced further (time box). A guess to check: shared tables that grow during a loop (the global GEP-offset
table; growths=6 at t1 and b8 alike, but at b8 a sibling's loop can be mid-pass when one grows, and re-runs).

## Boss #7735 item 1: why the spare worker slows panel (written 00:05, before the CSE probe)

CSE 102407: panel at T8, flag off, spare on against off: same visits, phase 0.312 -> 0.326 s, user 0.75 -> 0.94 s,
sys 0.13 -> 0.25 s, parks 525 -> 1147, in-flight waits 33 -> 69, steals 2093 -> 4251, 18 spares started. Mac hint
(ps17, AE_PRE_LOCKPROF): waits for the queue mutex 619 -> 2601, blocked 0.004 -> 0.066 thread-seconds; memo mutex
and thread starts small. Probe: panel and udlfb (where the spare helps), k1 k8 p8 and the same with AE_PRE_LOCKPROF
(kl8, pl8), five repeats, both flags.
Predictions:
- panel: queue-mutex blocked time with the spare is many times that without (5-20x) and of the order of the
  slowdown summed over threads; memo mutex and thread starts stay under 10% of it. The extra sys time is the
  futex traffic of those waits and of the parks.
- udlfb: the same rise in queue waits, but its phase is longer (1.4-1.6 s at T8), so it is a smaller share and
  the extra running threads still win.
- The profile itself costs under 3% of phase (kl8 against k8).

## 23:50 — D-089 (owner, Boss #7740): AE_I011 off only

From now on every arm is flag-off. 102408 (e2fsck items 1–2, ae-b5e9fc63) was cancelled after rep 1's 21 flag-off
arms (all rc=0, all vs-k1 equal, skip_ancestor=0 in every arm, so the old ancestor test did not bite on e2fsck). Its
pending successors were cancelled and resubmitted with FLAGS=off, after Nolan's 102438: 102455 lp-ps → 102456 fx-ps-b →
102457 sx-ps-a reps 2–3 (same run dir, 14 arms, no extras; rep 1's ARM/HOST saved as ARM.r1/HOST.r1) → 102458 fx-ps-a.
No prediction changes: the predictions for the flag-off arms stand; the AE_I011=1 ones are moot.
