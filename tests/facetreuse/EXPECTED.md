# Facet-merge fix (Boss #7720): predictions, written 2026-12-22 before running AE_FACET_REUSE

Profile (Mac, dep T1, ae-dvi2-facetprof): the facet step is almost all the per-base size loop (base_s ≈ 90% of the step
on e2ps), about 100 bases per merge on e2ps, no freed marks on any edge of the four small programs, and 96–99% of
the steps produce the same lifetimes and sizes as the node's previous step.

Fix AE_FACET_REUSE=1 (branch research/facet-reuse-nolan off PS's 403689ac): reuse the node's last result when the
merged state's sizes before the step and every contributing edge's input size map are the same shared objects.

| prediction | value |
|---|---|
| reuse hits among facet steps (small programs) | 70–95% (pointer identity is stricter than equal content) |
| facet-step time | −60–90% |
| dep T1 phase, e2ps | −15–30% (facet step is ~35% of the phase) |
| dep T1 phase, barcode | −3–7% |
| dep T1 phase, udlfb | −0–2% |
| dep T1 phase, panel | −3–10% |
| dep T1 phase, e2fsck | −8–20% |
| dep T8 phase | about the same relative gains as T1 |
| ledgers | identical to flag off, T1 and T8, all five programs and the tiny cases |
| peak memory | +0–15% |
| dep ÷ ICFG at T1 after the fix | e2ps 0.8–1.0 (from 1.11), e2fsck 0.80–0.90 (from 0.95) |

## Mac outcomes (single runs, load 3–4; CSE timing pending)

Changes after the first runs: the profile showed e2fsck has freed marks on 116,281 edges, which the first version
skipped. Version 2 adds lifetimes to the key (also copy-on-write) plus the SVFIR node count. Version 3 replaces the
per-thread cache with one shared, lock-striped cache, because at T8 the per-thread cache hit only 34% on e2fsck.
Final binary ae-facet-reuse3 = commit 1cc8e227.

| prediction | outcome |
|---|---|
| hits 70–95% | **held**: 69% e2ps, 75% barcode, 77% panel, 79% udlfb; e2fsck 73% (no freed marks) and 64% (freed marks); T8 the same with the shared cache |
| e2ps T1 phase −15–30% | **held**: 0.302 → 0.248 s (−18%) |
| barcode −3–7% | within noise (1.97 → 2.01 s); Mac single runs can't resolve it |
| udlfb −0–2% | within noise (1.52 → 1.57 s) |
| panel −3–10% | 0.289 → 0.272 s (−6%), single run |
| e2fsck T1 −8–20% | **missed (better)**: 44.4 → 33.3 s (−25%) |
| T8 same relative gains | **missed** for e2fsck: −11% (25.0 → 22.2 s); e2ps 0.219 → 0.196 s (−11%) |
| ledgers identical | **held**: tiny cases, five programs, T1 and T8, and the regress suite (1,548 ledgers, 131 cases × 13 modes) |
| peak memory +0–15% | **held**: e2fsck T1 +13% (4.97 → 5.60 GB) |
| dep ÷ ICFG after the fix | pending CSE |

## CSE outcomes (min of 5 / 3, gx08 alone)

| prediction | outcome |
|---|---|
| e2ps T1 −15–30% | **held**: −21% |
| barcode −3–7% | **held**: −4% (T8 +2%, within its noise) |
| udlfb −0–2% | **held**: 0% |
| panel −3–10% | **held**: −3% |
| e2fsck −8–20% | **held**: −16% (T8 −18%) |
| dep ÷ ICFG after the fix | **held**: e2ps 0.87, e2fsck 0.80 |
| memory +0–15% | **held** for e2fsck T1 (+1.4%); elsewhere −9% to +6% |
