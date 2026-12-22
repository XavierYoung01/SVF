#!/bin/bash
# D-086: e2fsck (k=4) check mode with the input key and AE_EXACT_MEMO_CHECK_VARS (ae-memokey-ps2), both flags.
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps2 AE_EXACT_MEMO_CHECK_VARS=100000
for f in ${FLAGS_LIST:-off i011}; do
  bash $R $H/diag/e2fsck.$f.check $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc $f check -ae-context-depth=4
done
