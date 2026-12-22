# Parallel speedup on top of the D-086 input key (Boss #7621 items 1-2), 2026-12-22

**On top of the input key, 8 threads give 0.9-1.7x; the old key gave 1.4-3.9x.** The input key is still faster at
one and at eight threads (two and four threads were run with the key on only). Three things take the remaining time: concurrent calls with identical inputs all miss and redo the
body, most of the remaining work sits in loops that run as one sequential task, and the set-up before the phase is serial.

## Build and checks
- Branch research/memo-input-key: trunk c5526630 merged (68842981); print-only dup counter fbd1e74c. The parallel
  runtime is trunk's (`AE_PRE_THREADS`), so this branch is the parallel engine plus D-086.
- regress, 131 cases x 13 modes (regress 14146bc): all 1,548 ledgers byte-identical key on vs off, flag off and
  `AE_I011=1`; the flag-off build equals trunk c5526630 (bin/ae-trunk-conf). The d-t16a/b modes run 16 threads.
- CSE: every run of every program, flag and arm has the same ledger as k1 of its repeat (0 differences in 296 runs),
  and k1 is the same across repeats.

## Setup
- CSE build ae-68842981. Jobs 102196 (gx10: udlfb, barcode, e2ps, panel; 5 repeats) and 102195 (gx03: e2fsck k=4;
  3 repeats). AMD EPYC 9254, 24 CPUs (12 cores + SMT siblings), `--exclusive=user` (no other users), one run at a time.
- 1-minute load at each run's start: at most 2.5 (gx10) and 5.2 (gx03; it includes the previous 8-thread run).
- Paper flags (v22 d1, AE_D074=0). Arms: k1 k2 k4 k8 = key on at n threads; o1 o8 = trunk's key; s1 = AE_PRE_SPAN;
  g1 = AE_PRE_DUG. Times are phase_s, minimum over repeats. Script: memokey-ps.sbatch; tables: speedup.py.

## Item 1: key off vs key on, one thread (phase s, min)

| program | flag off: off -> on | x | AE_I011=1: off -> on | x |
|---|---|---|---|---|
| e2ps | 2.40 -> 0.70 | 3.4 | 1.16 -> 0.44 | 2.6 |
| panel | 13.12 -> 0.50 | 26.5 | 3.09 -> 0.41 | 7.6 |
| barcode | 12.19 -> 3.74 | 3.3 | 8.89 -> 2.81 | 3.2 |
| udlfb | 12.98 -> 2.71 | 4.8 | 25.61 -> 4.81 | 5.3 |
| e2fsck | 82.94 -> 71.55 | 1.16 | 76.61 -> 70.33 | 1.09 |

## Item 2: T1/Tn with the key on (phase s, min)

| program | flag | T1 | T1/T2 | T1/T4 | T1/T8 | old key T1/T8 | T8 key on / old key |
|---|---|---|---|---|---|---|---|
| e2ps | off | 0.70 | 1.07 | 1.25 | 1.34 | 2.37 | 0.52 / 1.01 |
| panel | off | 0.50 | 1.11 | 1.43 | 1.56 | 2.79 | 0.32 / 4.70 |
| barcode | off | 3.74 | 0.95 | 0.95 | 0.99 | 1.79 | 3.77 / 6.81 |
| udlfb | off | 2.71 | 1.41 | 1.53 | 1.67 | 3.86 | 1.62 / 3.36 |
| e2fsck | off | 71.55 | 0.97 | 1.18 | 1.37 | 1.44 | 52.05 / 57.48 |
| e2ps | i011 | 0.44 | 1.04 | 1.19 | 1.28 | 2.04 | 0.35 / 0.57 |
| panel | i011 | 0.41 | 0.95 | 1.00 | 1.27 | 1.90 | 0.32 / 1.63 |
| barcode | i011 | 2.81 | 0.92 | 0.90 | 0.94 | 1.76 | 2.98 / 5.06 |
| udlfb | i011 | 4.81 | 1.19 | 1.29 | 0.93 | 2.00 | 5.15 / 12.78 |
| e2fsck | i011 | 70.33 | 1.00 | 1.26 | 1.41 | 1.45 | 49.71 / 52.68 |

## Where the time goes

**1. Concurrent duplicates.** Two activations with the same input that run at the same time both miss, and each
runs the body. With the old key each call string has its own entry, and activations of one call string never ran
concurrently (dup_same_context = 0 below), so its visits grow only 0.5-9%.
- Visits at 8 threads over 1 thread, key on: e2ps 1.49, panel 1.80, barcode 1.93 (1.85 already at 2), udlfb 2.64,
  e2fsck 1.06; with AE_I011=1: 1.34, 1.08, 1.85, 2.34, 1.04. With the old key: 1.005-1.09.
- Print-only counter `dup_stores` (fbd1e74c; Mac, predictions in EXPECTED-dup.md): a miss whose input another
  concurrent activation stored. It equals the extra misses over one thread in every run: barcode t2 116, t8 125;
  udlfb t2 11, t8 78; e2ps t2 0, t8 29. None of them shares a call string with the other run.
- A duplicate high in the call tree re-runs a whole subtree: barcode's 116 extra misses add 56k visits (+90%).

**2. Serial structure inside the phase.** Work/span at one thread (s1): e2ps 2.05, panel 2.96, barcode 1.52,
udlfb 3.68, e2fsck 1.60 (AE_I011=1: 1.87, 1.93, 1.44, 3.92, 1.73). Most of the work is in outermost loops that form
one dependence SCC, and each runs as one sequential task (g1, flag off):
- e2fsck: loops 44.8 of 71.0 s, 89% on single SCCs; e2fsck_pass1's loop 13.0 s, main's loop 12.2 s,
  e2fsck_pass4 2.6 s, e2fsck_run 2.6 s.
- udlfb: loops 1.76 of 2.70 s; dlfb_compress_hline's loop 1.11 s (41% of the phase), dlfb_render_hline 0.27 s.
- barcode: loops 2.03 of 3.76 s, 99.8% on single SCCs, over 57 encoder loops (Barcode_ean_encode 0.27, 0.17, 0.13;
  Barcode_Encode 0.27; Barcode_128_make_array 0.24; Barcode_i25_encode 0.13).
- e2ps: main's two loops, 0.43 of 0.62 s (70%).
- panel: lcd_write's loop, 0.17 of 0.50 s.

**3. Serial set-up outside the phase** (frontend + routes + prepare, one thread): e2fsck 13.2 s (routes 10.2 s),
barcode 0.56, e2ps 0.49, udlfb 0.33, panel 0.18. On e2ps it is as long as the 8-thread phase, on panel more than half of it.

## Proposal (not built)
A miss registers its input as running; a concurrent call with an identical input waits for that run's exit and then
hits. Rows cannot change, since a hit restores what a full run stores. Visits at n threads would fall back to the
one-thread count, leaving the work/span bound above (1.5-3.7). The wait is not a DAG edge, so the waiting thread must
keep running other ready tasks (as own-DAG waiting does) or it can deadlock. This needs a decision.

## Not done
- Item 3 (stale exit cells under AE_EXACT_MEMO_CHECK): parked as asked; it moves no row and no speedup number.
- The Mac timing script (timing.sh) never saw load < 3 and was stopped; item 1 comes from the CSE o1/k1 arms.

Raw: parallel-dep-20261207/dep-order/det/memokey-ps/cse/ (summary.txt, AE lines, cse/memokey-ps-{a,b}.md),
where/ (dup runs, AE_PRE_DUG on e2ps), thr/ (Mac thread check). CSE: m3-harness-20261210/runs/memokey-ps-{a,b}.
