#!/bin/bash
# Boss #7670: loop-span diagnostic (AE_PRE_SPAN + AE_PRE_LOOPSPAN, one thread, key on), binary ae-memokey-ps9, Mac
# (a model from one-thread times; CSE runs memokey-ls-ps-b / memokey-fl-ps-a2 repeat it on quiet nodes).
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps9 AE_PRE_SPAN=1 AE_PRE_LOOPSPAN=1 THREADS=1
mkdir -p $H/ls
for f in off i011; do
  bash $R $H/ls/barcode.$f.s9 $P/ceiling-20261214/inputs/barcode-0.96.bc $f on
  bash $R $H/ls/udlfb.$f.s9 $L/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc $f on
  bash $R $H/ls/e2ps.$f.s9 $P/ceiling-20261214/inputs/e2ps-4.34.bc $f on
  bash $R $H/ls/panel.$f.s9 $L/32_7a_cilled_linux-3.8-rc1-drivers--staging--panel--panel.ko-main.cil.out.bc $f on
done
for f in off i011; do bash $R $H/ls/e2fsck.$f.s9 $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc $f on -ae-context-depth=4; done
echo finished >> $H/ls/done9
