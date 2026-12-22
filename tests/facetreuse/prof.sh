#!/bin/bash
# Nolan, Boss #7720: dep-order T1 with AE_FACET_PROF=1 and AE_DVI_COST=1 on the five programs (Mac, ae-dvi2-facetprof).
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/../worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/bin/${PBIN:-ae-dvi2-facetprof} AE_MEMO_INFLIGHT=1 AE_S1_CENSUS=0 AE_FACET_PROF=1 AE_DVI_COST=1
tag=${TAG:-p}
bash $R /Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/cyclemap-nolan/facet/prof/$tag.e2ps /Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/ceiling-20261214/inputs/e2ps-4.34.bc off on
bash $R /Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/cyclemap-nolan/facet/prof/$tag.panel /Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207/bench-select/bc/SVC/ldv-consumption/32_7a_cilled_linux-3.8-rc1-drivers--staging--panel--panel.ko-main.cil.out.bc off on
bash $R /Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/cyclemap-nolan/facet/prof/$tag.barcode /Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/ceiling-20261214/inputs/barcode-0.96.bc off on
bash $R /Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/cyclemap-nolan/facet/prof/$tag.udlfb /Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207/bench-select/bc/SVC/ldv-consumption/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc off on
[ -n "$SKIP_E2FSCK" ] || bash $R /Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/cyclemap-nolan/facet/prof/$tag.e2fsck /Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc off on -ae-context-depth=4
echo done
