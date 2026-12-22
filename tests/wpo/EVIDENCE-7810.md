# Evidence for sec-theory revision 2 (Boss #7810, Reviewer #7808)

Binary ps24 = c4087d90 + two print-only diagnostics (this commit). Frozen D-095 flags, Mac, AE_I011 off.
Run dirs under `parallel-dep-20261207/dep-order/det/memokey-ps/`.

| item | measurement | result | dir |
|---|---|---|---|
| Theorem P | AE_PRE_DAG_DUMP, dep order vs ICFG order (no -ae-dep-order), T1; tests/wpo/thp-compare.py | dependence-order pairs not ordered by ICFG order: 0 on all five programs (e2fsck 876 lists + 15 indirect-target lists); ICFG-ordered pairs left unordered: e2ps 134,497, panel 50,900, barcode 80,172, udlfb 50,475, e2fsck 740,502 | thp/ |
| E2 / S4 | AE_MEMO_SUBSET_COUNT=2 on e2fsck | 24 strict containment hits at T1 (e2fsck_pass1 22, quota_compare_and_update 1, e2fsck_run 1), identical heads in 3 T8 runs; AE_NO_MEMO_HEADS=<24 heads> leaves the ledger byte-identical | cm/sub, cm/t8-{1,2,3}, cm/refuse |
| E2 | -ae-component-memo-check under overlays | reports uncovered=hits for every hit (19,628/19,628), and its stored-input rule removes the strict hits (0): not usable as evidence | cm/chk |
| C1 / S2 | AE_LOOP_SKIP_GUARD refused_entries T1 vs T8 | e2ps 4 vs 4-6, panel 0 vs 8-22, barcode 1 vs 31-46, udlfb 2 vs 36-39, e2fsck 15 vs 49 | dg/, dg2/, cm/ |
| C1 / S2 | -ae-loop-skip-repeat=false (every skip refused) | ledgers identical on all five (T1; four also T8); e2ps main tables differ at 846 nodes (AE_PRE_DIGEST per node) | dg/*.noskip*, dg2/e2ps.ns*, cm/noskip |
| E1 | AE_PRE_DIGEST per node, T1 vs T8 | main's tables identical on e2ps, panel, barcode, udlfb (2-3 T8 runs each); per-call-string activation digests compare the last activation that ran, which differs between runs, so they are not a like-for-like test | dg2/ |
| E3 / G4 / G11 | AE_WPO_A stats | lookups=0 missing=0 bits_kept_going=0 in 272 CSE timed runs (fz-ps-b) and e2fsck T1/T8 (Mac); no_common_loop=0 in 28 wa runs | cse/memokey-fz-ps-b, wa/, cm/ |
| G8 | AE_PRE_SPARE cap_hits | 0 in 132 CSE runs with the spare on | cse/memokey-fz-ps-b |
