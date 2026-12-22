#!/bin/bash
# AE_WPO_CHECK=exit (Boss #7760/#7764) on the five programs, paper flags (e2fsck k=4), binary ps18.
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
W=$P/dep-order/det/memokey-ps/wpo
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps18 AE_WPO_CHECK=exit AE_WPO_CHECK_PRINT=400
bash $R $W/p.e2ps $P/ceiling-20261214/inputs/e2ps-4.34.bc off off
bash $R $W/p.panel $L/32_7a_cilled_linux-3.8-rc1-drivers--staging--panel--panel.ko-main.cil.out.bc off off
bash $R $W/p.barcode $P/ceiling-20261214/inputs/barcode-0.96.bc off off
bash $R $W/p.udlfb $L/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc off off
bash $R $W/p.e2fsck $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc off off -ae-context-depth=4
