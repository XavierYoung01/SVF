#!/bin/bash
# In-flight wait on programs (Boss #7644): key on, wait on, binary ae-memokey-ps5, Mac (counts only).
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps5 AE_MEMO_INFLIGHT=1
mkdir -p $H/fl
f=$1
for t in 1 2 8; do
  THREADS=$t bash $R $H/fl/barcode.$f.t$t $P/ceiling-20261214/inputs/barcode-0.96.bc $f on
  THREADS=$t bash $R $H/fl/udlfb.$f.t$t $L/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc $f on
  THREADS=$t bash $R $H/fl/e2ps.$f.t$t $P/ceiling-20261214/inputs/e2ps-4.34.bc $f on
  THREADS=$t bash $R $H/fl/panel.$f.t$t $L/32_7a_cilled_linux-3.8-rc1-drivers--staging--panel--panel.ko-main.cil.out.bc $f on
done
echo "$f finished" >> $H/fl/done
