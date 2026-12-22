# In-flight memo wait (Boss #7644): report, 2026-12-22

Branch research/memo-input-key. The code is 1eeec782 (`AE_MEMO_INFLIGHT=1`, on top of 68842981, which is the D-086 key with trunk c5526630 merged). The CSE timing script is 3a96b2c5 (memokey-fl-ps.sbatch). Predictions and Mac outcomes are in [EXPECTED-inflight.md](EXPECTED-inflight.md).

## What it does

The wait applies with the input key on, at 2+ threads, inside the phase:
- A miss registers its input as running.
- A later probe with the same input waits for that run's entry, then hits it.

While waiting, the thread:
- releases its shared engine holds;
- runs ready tasks of its own task graph (the graph its current task belongs to), nested at most 4 deep;
- sleeps when its graph has nothing ready, until a task is pushed or an entry is stored.

It does not run tasks of other graphs. Such a task would execute on top of the waiting call with that call's thread-local state still installed (loop address growth, census markers), and the task bodies do not reinstall it.

**Recursion:**
- A running record whose call string is a strict prefix of the caller's (an ancestor) is not waited on.
- Recursive callees skip the wait.
- Both counters stayed 0 everywhere, because recursive functions never reach the memo (shared slots, D-076).
- A waits-for cycle would need a call-graph cycle, so the wait cannot deadlock.

**Counters (print-only, on the `AE_MEMO_INFLIGHT` line):** registered, waits, wait_hits, wait_no_entry, helped_tasks, idle_waits (the wait found nothing to run at least once), sleeps, nest_capped, skip_ancestor, skip_recursive, released_unstored, listed_at_end.

## Checks

**Tiny cases:** fl_sib, fl_nest, fl_rec and fl_root, with 10 stress runs per arm at t2 and t8, under both flags.
- No run hung.
- Every ledger equals the t1 key-on ledger and the call-string-key ledger.
- With AE_I011=1, the sibling calls overlapped in every run: 2 misses without the wait. With the wait, misses equal t1's in every run.
- With the flag off, the sibling calls never overlapped.

**Regress:** all 1,548 ledgers with the wait on are byte-identical to key on and to key off, with the flag off and with AE_I011=1.

**Programs:** 240 runs on CSE gx10 (EPYC 9254, 24 CPUs, no other user's job on the node).
- Every ledger equals k1, and k1 is equal across the 5 repeats.
- e2fsck (k=4): 38 runs on CSE gx08 (job 102323, binary ae-0c62e9fe, no other user's job on the node; minimum of 3, load 1.1–3.0). Every ledger equals k1, and k1 is equal across the 3 repeats.

## Speedup (phase time, minimum of 5, e2fsck minimum of 3; load 0.5–3.0)

Arms:
- k = the key with the wait;
- n8 = the key without the wait at 8 threads (this morning's k8);
- o1 = the call-string key at one thread (this morning's T1).

| program | flag | k1 s | T1/T2 | T1/T4 | T1/T8 | T1/T8 without wait | o1 ÷ k8 | visits k8/k1 | without wait | k8 waits (idle) |
|---|---|---|---|---|---|---|---|---|---|---|
| udlfb | off | 2.71 | 1.47 | 1.55 | 1.72 | 1.63 | 8.2 | 1.02–1.03 | 2.29–2.75 | 25–39 (25–39) |
| udlfb | i011 | 4.77 | 1.26 | 1.51 | 1.62 | 0.89 | 8.7 | 1.03–1.06 | 2.13–2.46 | 44–49 (40–49) |
| barcode | off | 3.75 | 0.96 | 0.97 | 1.13 | 1.01 | 3.7 | 1.00 | 1.89–1.94 | 26–29 (24–25) |
| barcode | i011 | 2.79 | 0.97 | 0.96 | 1.15 | 0.93 | 3.7 | 1.00–1.01 | 1.85–1.88 | 11–19 (8–19) |
| e2ps | off | 0.70 | 1.09 | 1.33 | 1.48 | 1.34 | 5.0 | 0.97–0.99 | 1.54–1.70 | 32–36 (19–23) |
| e2ps | i011 | 0.44 | 1.03 | 1.18 | 1.30 | 1.25 | 3.4 | 0.99 | 1.27–1.36 | 20–24 (14–19) |
| panel | off | 0.50 | 0.97 | 1.46 | 1.63 | 1.62 | 42.8 | 1.03–1.04 | 1.63–1.79 | 26–43 (20–35) |
| panel | i011 | 0.41 | 0.97 | 0.99 | 1.26 | 1.28 | 9.5 | 1.01–1.02 | 1.07–1.11 | 17–20 (16–20) |
| e2fsck | off | 71.59 | 0.99 | 1.12 | 1.39 | 1.36 | 1.6 | 1.00–1.01 | 1.07–1.08 | 24–25 (20–22) |
| e2fsck | i011 | 69.57 | 0.99 | 1.22 | 1.40 | 1.38 | 1.5 | 1.01–1.02 | 1.04–1.05 | 18–19 (16–17) |

The four small programs are minimum of 5 at load 0.5–2.2 (gx10); e2fsck is minimum of 3 at load 1.1–3.0 (gx08). The full tables, with o1 and o1/k1, are in [cse-memokey-fl-ps-b.md](cse-memokey-fl-ps-b.md) and [cse-memokey-fl-ps-a2.md](cse-memokey-fl-ps-a2.md).

## Reading

- **The wait removes the duplicate work.** Visits at 8 threads are 0.97–1.06× of one thread, against 1.07–2.75× without it.
- **The speedup rises only a little.** T1/T8 is 1.13–1.72 (e2fsck 1.39–1.40), against 0.89–1.63 without the wait (e2fsck 1.36–1.38). The largest gains are where the duplicates were worst: udlfb with I011 goes from 0.89 to 1.62, and barcode from 0.93–1.01 to 1.13–1.15.
- **What is left is the ceiling measured before.** Work/span at one thread on these four programs is 1.4–3.9 (barcode 1.52 and 1.44, udlfb 3.68 and 3.92). It is set by loops that form one dependence SCC and run as one task.
- **T1/T2 is at or below 1 on barcode, panel and e2fsck.** At 2 threads, user time is about equal to wall time, so the second thread is almost never busy. The cause is not yet known.
- **Most waits find nothing else to run in their own graph and sleep** (idle_waits is close to waits). There are 11–49 waits per run; their sleeping time is not measured.
- **Absolute gain over this morning's engine (o1 ÷ k8): 3.4–43× on the four small programs, 1.5–1.6× on e2fsck.** Panel's 43 is mostly the key: o1/k1 = 26. On e2fsck the key alone gives 1.1–1.2× (o1/k1).
