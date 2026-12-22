# Boss #7769: one frozen binary with facet reuse (predictions written 2026-12-23 00:40, before the CSE runs)

Binary ae-3bdb8488 = research/memo-input-key a41e5866 + Nolan's AE_FACET_REUSE (1cc8e227, tests 09988281), merged
without conflicts. Flag off only (D-089). Every arm runs on this one binary.

## Checks already run (Mac, ps19 = 3bdb8488)
- regress, all 13 modes, paper flag set (key, wait, spare, indirect, routes thread): 1,548 ledgers byte-identical
  with AE_FACET_REUSE=1 and without, and without it identical to m8fx (ps15 = 266b05ac, same flags). Status
  counts identical to m6sx/m8fx.
- five programs, paper flags (e2fsck k=4): T1 without facet reuse is the reference; T1 and T8 with it: see
  fr/summary (e2fsck pending at the time of writing).

## Arms (CSE memokey-fr-ps.sbatch; letters as memokey-lp-ps plus `*f*` = AE_FACET_REUSE=1)
- fk1: new T1 (key, wait, facet). k1: the same without facet (facet gain at T1). o1: everything off (this
  morning's engine, same binary).
- fx2 fx4 fx8: + indirect targets. fb2 fb4 fb8: + indirect + spare. fk8, fp8: wait only, + spare only.
- e2fsck also rfx8, rfb8 (routes thread). Probes in repeat 1: fki8 fbi2 fbi8 (AE_PRE_IDLE).

## Predictions
1. Every ledger equals k1 of its program and repeat (facet reuse is exact; Nolan #7766 and the Mac checks).
2. Visits: fk1 equals k1 exactly; T8 arms as before (fb8 on barcode 1.20-1.29 x T1, others 0.97-1.06).
3. fk1 / k1 phase time: e2ps 0.75-0.85, e2fsck 0.80-0.88, barcode 0.93-1.00, panel 0.94-1.00, udlfb 0.97-1.02
   (Nolan's 1-thread ratios 0.79, 0.84, 0.96, 0.97, 1.00).
4. T1/T8 relative to the new T1 (fk1 / fb8): within 0.1 of the b8 values in REPORT-7697 (udlfb 1.99,
   barcode 2.60, e2ps 1.46, panel 1.57) and e2fsck 1.74 (102408 rep 1). Facet reuse removes work from serial
   and parallel parts alike; Nolan's 8-thread ratio on e2fsck (0.82) is close to his 1-thread ratio (0.84).
5. old-key T1 / fb8 rises by about 1 / (fk1 / k1): e2ps 5.0 -> 6.0-6.7, e2fsck 1.97 -> 2.2-2.5, others +0-7%.
6. Facet hits / (hits + misses) at T1: 69-85% (Mac fr/summary: e2ps 69%, panel 77%, barcode 75%, udlfb 79%).

## Mac check outcome (fr/summary, 00:31-00:35)

```
00:31:36 regress fr1 vs fr0: tsv=    1548 differing_tsv=0
00:31:37 regress fr0 vs m8fx: tsv=    1548 differing_tsv=0
00:31:42 e2ps f1 rows=    2099 node_visits=17059 AE_FACET_REUSE hits=14241 misses=6424 equal
00:31:44 e2ps f8 rows=    2099 node_visits=16877 AE_FACET_REUSE hits=14072 misses=6594 equal
00:31:48 panel f1 rows=     668 node_visits=26168 AE_FACET_REUSE hits=22788 misses=6820 equal
00:31:49 panel f8 rows=     668 node_visits=27114 AE_FACET_REUSE hits=23645 misses=6705 equal
00:32:03 barcode f1 rows=    4012 node_visits=63199 AE_FACET_REUSE hits=50384 misses=16626 equal
00:32:07 barcode f8 rows=    4012 node_visits=66806 AE_FACET_REUSE hits=53476 misses=17170 equal
00:32:19 udlfb f1 rows=    2226 node_visits=42192 AE_FACET_REUSE hits=36712 misses=9564 equal
00:32:22 udlfb f8 rows=    2226 node_visits=43718 AE_FACET_REUSE hits=37213 misses=10154 equal
00:35:00 e2fsck f1 rows=   17899 node_visits=153221 AE_FACET_REUSE hits=73201 misses=27053 equal
00:35:38 e2fsck f8 rows=   17899 node_visits=159033 AE_FACET_REUSE hits=76604 misses=27248 equal
```

All five programs: T1 and T8 with facet reuse give the T1 ledger without it. Facet hit share at T1: e2ps 69%, panel 77%, barcode 75%, udlfb 79%, e2fsck 73%.

CSE (SUBMISSIONS.tsv): build 102479 (ae-3bdb8488); lp-ps 102487 -> memokey-fr-ps-b 102488 -> memokey-fr-ps-a 102489 on gx02, 20 CPUs each (the 64-CPU user cap; at most 8 threads run). 102484/102485 started on gx03 beside rs-screen and were cancelled within a minute; their summary lines in memokey-lp-ps are discarded (the later job's lines for the same arm win).
