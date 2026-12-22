#!/bin/bash
# dup_stores check (Boss #7621): key on, flag off, binary ae-memokey-ps4, Mac (counts only).
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps4
for t in 1 2 8; do
  THREADS=$t bash $R $H/where/barcode.off.on.dup.t$t $P/ceiling-20261214/inputs/barcode-0.96.bc off on
  THREADS=$t bash $R $H/where/udlfb.off.on.dup.t$t $L/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc off on
  THREADS=$t bash $R $H/where/e2ps.off.on.dup.t$t $P/ceiling-20261214/inputs/e2ps-4.34.bc off on
done
