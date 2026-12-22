# Facet-merge fix (Boss #7720): AE_FACET_REUSE

Branch `research/facet-reuse-nolan`, commit 1cc8e227 = PS's 403689ac + the fix (default off). Engine flags as in #7718
(AE_MEMO_INPUT_KEY=1 AE_MEMO_INFLIGHT=1 AE_S1_CENSUS=0, AE_I011 off per D-089), dep-order unless marked ICFG.

## 1. Profile of the facet step (Mac, dep T1, print-only `AE_FACET_PROF`, ae-dvi2-facetprof)

| program | facet steps | facet s | objects per step | same result as the node's last step | edges with freed marks | release calls (effective) |
|---|---|---|---|---|---|---|
| e2ps | 20,665 | 0.118 | 104 | 96.6% | 0 | 0 |
| barcode | 67,010 | 0.124 | 27 | 99.8% | 0 | 0 |
| udlfb | 46,276 | 0.028 | 4.6 | 99.6% | 0 | 0 |
| panel | 29,608 | 0.028 | 9.5 | 99.5% | 0 | 0 |
| e2fsck | 177,686 | 8.25 | 283 | 98.5% | 116,281 | 94.5M (0.92M) |

The per-object loop is 90% (e2ps) and 96% (e2fsck) of the step; on barcode 70%, on udlfb and panel 33–40%, where
branch refinement and dropped-base checks take the rest (19–44%). The fix skips the per-object loop only.

## 2. The fix

The step depends only on the merged state's size map (and lifetimes when an input carries a freed mark) before it,
and per route edge on the edge, its dropped bases, and its input's size map and lifetimes. These are shared and copied
on write, so the same handle means the same content. A per-node cache (shared by threads, 64 lock stripes) keeps the
last step's key and result; a hit adopts the result. The SVFIR node count is in the key when freed marks are present.

## 3. Exactness

- Ledgers identical, flag on vs off, T1 and T8: six tiny cases and five programs (Mac); every CSE arm and repeat.
- Regress suite (own copy `regress-nolan`, 131 cases × 13 modes): 1,548 ledgers byte-identical; reuse fired in 384 runs.

## 4. CSE timing (gx08, no other jobs, load ≤ 2.4; min of 5, e2fsck min of 3; arms rotated in one job)

Jobs 102437 (small) and 102438 (e2fsck). Baseline ae-403689ac, fix ae-1cc8e227.

| program | dep T1 before → fix | fix÷before T1 | T8 before → fix | fix÷before T8 | dep÷ICFG T1 | dep÷ICFG T8 | total dep÷ICFG T1 | hits |
|---|---|---|---|---|---|---|---|---|
| e2ps | 0.699 → 0.548 s | 0.79 | 0.457 → 0.381 | 0.83 | 1.11 → **0.87** | 1.03 → 0.86 | 1.21 → 1.08 | 69% |
| barcode | 3.779 → 3.620 | 0.96 | 3.203 → 3.277 | 1.02 (noisy: 3.28–3.70) | 0.93 → 0.89 | 0.95 → 0.97 | 0.96 → 0.93 | 75% |
| udlfb | 2.694 → 2.693 | 1.00 | 1.611 → 1.608 | 1.00 | 0.32 → 0.32 | 0.69 → 0.69 | 0.35 → 0.35 | 79% |
| panel | 0.497 → 0.483 | 0.97 | 0.290 → 0.278 | 0.96 | 0.42 → 0.41 | 0.55 → 0.53 | 0.50 → 0.50 | 77% |
| e2fsck | 71.7 → 60.1 | 0.84 | 51.7 → 42.5 | 0.82 | 0.95 → **0.80** | 0.87 → **0.72** | 1.01 → **0.87** | 69% |

- Flag off on the fix binary (x1) is 0.99–1.00× the baseline on all five.
- Peak memory, fix ÷ before: −9% to +6% across programs and thread counts (e2fsck +1.4% at T1, 4,376 → 4,439 MB).
- Speedup 1→8 threads, dep with the fix: e2ps 1.44, barcode 1.10, udlfb 1.67, panel 1.74, e2fsck 1.41.

Per-program repeats, loads and co-tenants: `cse/facet-*/summary.txt`, `cotenants.txt`; table built by `build_facet.py`.
Predictions and outcomes: `EXPECTED.md`.
