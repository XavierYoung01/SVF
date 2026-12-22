# In-flight wait (Boss #7644): predictions written before the first run, 2026-12-22 ~20:10

Binary: research/memo-input-key + AE_MEMO_INFLIGHT (this commit's parent build, bin/ae-memokey-ps5). Flags: run.sh's
paper flags. "stress" = AE_PRE_STRESS=100 (random delay up to 100 us before each task), to make concurrent calls
likely. Counters: AE_EXACT_MEMO hits/misses and the AE_MEMO_INFLIGHT line.

Everywhere: no run hangs (60 s cap per tiny run); every ledger equals the one-thread key-on ledger of its flag, and the
call-string key's; skip_ancestor = 0 (an ancestor with the same input needs recursion, and recursive functions get no
frame, so no memo probe); released_unstored = 0 and listed_at_end = 0 (every registered run stores).

| case | t1 (in-flight on or off) | t8 stress, in-flight off (10 runs) | t8 stress, in-flight on (10 runs) |
|---|---|---|---|
| fl_sib | misses 1, hits 1; registered 0 | misses 1 or 2; at least one run with 2 | misses 1 in every run; registered 1; waits 0 or 1, wait_hits = waits |
| fl_nest | misses 2 (mid, leaf), hits 3 | misses 2-5 | misses 2 in every run; waits 0-3, some nested |
| fl_rec | g: misses 1, hits 1; f never probed (its calls from g are capped, D-076) | misses 1-2 | misses 1; skip_recursive 0 |
| fl_root | leaf: misses 1, every other leaf(4) call hits | misses 1-3 | misses 1 |

A miss here means a probe that ran the body. Under in-flight, a waited probe that then hits counts as a hit.

## Tiny outcome (run 19:45-19:47, tiny-fl.py)

No hang, no crash; every ledger (t1, t2, t8, wait on/off, call-string key) equals the t1 key-on ledger, both flags.
Misses at t2/t8 with the wait on equal t1's in every run (sib 1, nest 2, rec 1, root 1); skip_ancestor, skip_recursive,
released_unstored, listed_at_end and nest_capped are 0 everywhere.

Misses against the prediction: with the flag off, the stress runs never overlapped the sibling calls (t8, wait off: 1
miss in 10/10 runs), so the wait never fired; with AE_I011=1 they always overlapped (sib 2 misses 10/10, nest 5), and
the wait brought every run back to t1's count (sib waits 10 in 10 runs, nest 20, rec 10; all wait_hits). Almost every
wait found nothing else to run in its own task graph (idle 10/10, 20/20; t2 nest 16 of 19, 6 tasks helped).

## Programs, Mac, counts only (predictions written 2026-12-22 ~19:50, before the run)

Binary ae-memokey-ps5, key on, wait on, t1/t2/t8, flag off and AE_I011=1, barcode, udlfb, e2ps, panel. Without the
wait (ps4, flag off): barcode t1 194 misses / 62,870 visits, t2 310 / 119,170; udlfb t8 465 / 104,860; e2ps t8 78 / 26,961.

- Ledgers at t2 and t8 equal t1's and the call-string key's.
- Misses at t2 and t8 equal t1's, plus at most nest_capped + wait_no_entry (both predicted 0-5).
- Visits at t8 within 1.05x of t1 on every program (barcode ~63k, udlfb ~42k, e2ps ~17k).
- waits: barcode ~100-130 at t2, udlfb ~80, e2ps ~30 at t8; most of them idle (more than half find nothing to run).
- No hang (600 s cap); released_unstored = listed_at_end = 0.

## Programs outcome (Mac, 19:49-19:51, one run each; fl.sh, counts only)

Ledgers at t2 and t8 equal t1's on all four programs, both flags; regress (1,548 ledgers, wait on, both flags) equals
the key-on and call-string-key ledgers. No hang; released_unstored = listed_at_end = nest_capped = wait_no_entry = 0.

| program, flag | t1 misses / visits | t8 misses / visits | t8 ÷ t1 visits | t8 waits (idle) |
|---|---|---|---|---|
| barcode off | 194 / 62,870 | 194 / 62,929 | 1.001 | 30 (28) |
| barcode i011 | 327 / 101,477 | 327 / 101,925 | 1.004 | 19 (15) |
| udlfb off | 387 / 42,192 | 387 / 43,486 | 1.031 | 26 (26) |
| udlfb i011 | 670 / 62,256 | 691 / 65,825 | 1.057 | 46 (42) |
| e2ps off | 49 / 17,059 | 49 / 16,593 | 0.973 | 32 (22) |
| e2ps i011 | 62 / 20,403 | 62 / 20,177 | 0.989 | 25 (21) |
| panel off | 297 / 26,168 | 297 / 26,643 | 1.018 | 47 (42) |
| panel i011 | 371 / 33,943 | 371 / 34,477 | 1.016 | 24 (23) |

Miss against the prediction: udlfb i011 t8 has 21 more misses than t1 with no duplicate store (dup_stores = 0;
stored inputs 691 vs 670): 21 inputs that the one-thread order never produces. The same order effect is what makes the
call-string key's t8 visits 1.005-1.09x its t1 (CSE, 102196); the wait cannot remove it.
Waits are fewer than predicted (barcode t2 10, not ~100-130): a duplicate run of a call also re-runs every call inside
it, so one wait at the outer call removes the duplicates of all its inner calls (probably most of the 116 duplicate stores counted
before were mostly such inner calls).
