# 440013b9: race-free capped-recursion lookup, gates and paper runs (Boss #7891, #7895; D-097), 2026-12-23

**Race (TSan on 424d46f3, Room #7893).** ae-tsan-424d46f3 (GCC 14) at T8, paper flags: 0 warnings on 139 tiny cases and
the four small programs; 125 on e2fsck (k=4), all one cause. `recTopCall` read the shared NodeBS `recTopCalls_` with
`test()`, which moves the set's mutable search cursor (`CurrElementIter`, SparseBitVector.h:568), so concurrent lookups
wrote one field. Only e2fsck has calls into recursive SCCs (AE_RECURSIVE_TOP calls=388; the others 0, and test() returns
early on an empty set). Ledgers were still equal to release.

**Fix (440013b9).** capPrepare builds a sorted, duplicate-free `std::vector<NodeID>`; `recTopCall` uses
`std::binary_search`. Unconditional, no flag; iteration order and the stats line unchanged.

## Gates (all pass)

| check | result |
|---|---|
| regress on the Mac (ps33 = 440013b9), out.fx33 (strict) and out.fx33r | 1,548/1,548 tsv byte-identical to out.ds32 / out.ds32r (424d46f3) |
| CSE gate440-ps (job 102711): five programs at T1 and T8 | every ledger byte-identical to every rfb1/rfb8 repeat of 424d46f3 |
| CSE tsan440-ps (job 102712), ae-tsan-440013b9 at T8 | 0 warnings, 0 log files: 139 tiny cases, four small programs, e2fsck; ledgers equal release |

## Redone on 440013b9

- Loop-head rule off (AE_WPO_A=0, job 102711): at T1 and T8 every ledger byte-identical to the rule-on run.
- Digests (det/memokey-ps/ds3, digcmp.py): 15 T1-vs-T8 comparisons, root 0 differ, 36-920 common activations,
  3,086-77,438 nodes, 0 differ, 0 nodes in one run only; ledgers and T1 digest files byte-identical to ds2 (424d46f3).
- DAGs (det/memokey-ps/thp440): every count identical to thp424; same L/T blocks, only their order in the file differs.
- Constant GEP (det/memokey-ps/gep440): g1, g8, gc1 byte-identical to gep424 (p[8] still Safe).
- Paper runs memokey-fs3-ps-b (102713, four programs x 11 arms x 5 reps) and -a (102714, e2fsck x 11 x 3), gx01,
  20 CPUs: 253 runs, all rc=0 and equal to k1; final table cse/final-table-440013b9.md, every sec-eval number from
  eval-numbers.py (checked to reproduce draft 2's 424d46f3 numbers from memokey-fs2-ps-{b,a}).
- Counters in all 253 runs: AE_WPO_A lookups=0 missing=0 bits_kept_going=0; AE_PRE_SCATTER outside 0;
  AE_ACT_EMPTY_OUTSIDE put=0; cap_hits=0; max spares 28 (424d46f3: 27); no strict abort or access miss.
- Co-tenant: Room job 102721 (c2-redec, same user, 16 CPUs) ran on gx01 04:51-05:00 beside 9 of the 33 e2fsck runs
  (load up to 16.77). Without them no minimum phase time moves by more than 3% (rfk8 39.81 -> 41.01 s); the
  minimum came from an overlapped run for rfk8, rfx8, rfbc1, o1 and k1.
