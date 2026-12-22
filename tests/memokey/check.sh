#!/bin/bash
# D-086: AE_EXACT_MEMO_CHECK with the input key on the five programs (hits re-run, exits compared).
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps1
for f in off i011; do
  bash $R $H/big/e2ps.$f.check $P/ceiling-20261214/inputs/e2ps-4.34.bc $f check
  bash $R $H/big/panel.$f.check $L/32_7a_cilled_linux-3.8-rc1-drivers--staging--panel--panel.ko-main.cil.out.bc $f check
  bash $R $H/big/barcode.$f.check $P/ceiling-20261214/inputs/barcode-0.96.bc $f check
  bash $R $H/big/udlfb.$f.check $L/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc $f check
done
for f in off i011; do
  bash $R $H/big/e2fsck.$f.check $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc $f check -ae-context-depth=4
done
echo "$(date +%T) check all done" >> $H/big/driver.log
