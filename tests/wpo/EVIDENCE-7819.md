# AE_DET_STRICT gate (Boss #7819, #7825), 2026-12-23

Frozen binary: c4087d90 + `AE_DET_STRICT=1` = **424d46f3** (31d6711b: skip guard and identical-input component memo;
424d46f3: the touched put-back also carries memory-definition support). ac52b433 and the digest code are print-only.
Mac runs: `parallel-dep-20261207/dep-order/det/memokey-ps/ds2/` (bin ae-memokey-ps32 = 424d46f3 + print-only),
reference c4087d90 ledgers `ds/<prog>.ref1.tsv` (e2fsck also equals `cm/sub.tsv`). Env as D-095 plus `AE_DET_STRICT=1`.

## Verdict ledgers

| check | result |
|---|---|
| regress, flag off (ds32r) and on (ds32), 131 cases x 13 modes (t1, t16 stress seeds 1 and 2) | 1,548/1,548 tsv byte-identical to c4087d90 (out.wa1) |
| five programs, T1 and three T8 runs, flag on | all byte-identical to c4087d90 T1 |
| CSE memokey-fs2-ps-b (424d46f3, four programs, 11 arms x 5 reps) | 220/220 equal to k1 and to c4087d90's fz-ps-b k1 |

## Tables (digest, AE_PRE_DIGEST + AE_PRE_DIGEST_BY_INPUT + AE_PRE_DIGEST_INPUT_LIFETIMES)

main's tables (root): identical T1 vs T8 on all five, three T8 runs each.
Activations keyed by call string + hash(callee name, canonical input text, lifetimes); memo-hit activations unkeyed.

| program | common activations / nodes per T1-T8 comparison | differ |
|---|---|---|
| e2ps | 36-37 / 3,086-3,441 | 0 |
| panel | 185-195 / 8,340-8,971 | 0 |
| barcode | 42-172 / 5,017-31,329 | 0 |
| udlfb | 263-268 / 13,118-13,797 | 0 |
| e2fsck | 918-922 / 76,485-76,611 | 0 |

Found on the way (fixed in 424d46f3): with 31d6711b, udlfb had one activation per run whose tables differed T1 vs T8 in
memory-support (`M`) lines only, in 2 of 5 eight-thread runs (dg6, dg7). Cause: a component-memo hit on a node already
touched in the activation (PreSchedule.cpp touched put-back; e2fsck touched_put = every overlay hit) copied state and
defined scalars from the memo run but not memory support. With 424d46f3: 0 of 5 (dg8), then 0 in all 15 above.
Earlier key bugs (print-only): the probe key's unit index is run-dependent (hash the name); hits kept a stale key.

## Counters at T1 (c4087d90 -> 424d46f3)

| program | node visits | skips | refused (entry count) | containment hits |
|---|---|---|---|---|
| e2ps | 17,337 -> 17,233 | 40 -> 42 | 4 -> 0 | 0 |
| panel | 26,168 -> 26,168 | 107 -> 107 | 0 | 0 |
| barcode | 64,610 -> 64,589 | 259 -> 260 | 1 -> 0 | 0 |
| udlfb | 42,198 -> 42,114 | 164 -> 166 | 2 -> 0 | 0 |
| e2fsck | 153,689 -> 132,813 | 282 -> 273 | 15 -> 0 | 24 -> 0 |

T8/T1 visits (424d46f3): e2ps 0.973, barcode 0.995-1.001, panel 1.000-1.011, udlfb 1.003-1.009 (CSE), e2fsck 1.000-1.008 (Mac).
CSE phase time strict / c4087d90 (min of 5): rfb1 0.99-1.02, rfb8 0.97-1.02, o1 0.99-1.01.

Every run: AE_WPO_A lookups=0 missing=0 bits_kept_going=0; AE_PRE_SCATTER outside=0; cap_hits=0 (max 27 spares).
GEP-offset table: field limit 0 makes every object field-insensitive (ObjTypeInfo max limit = MaxFieldLimit, never raised;
PAG::getGepObjVar returns the FI object), so no GepObjVar exists and the table is never written; refused_gep=0.
