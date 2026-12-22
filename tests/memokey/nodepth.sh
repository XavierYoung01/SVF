#!/bin/bash
# D-086: e2fsck (k=4) with the unsound nodepth key, after big.sh (PID in big.pid) ends: how many extra hits, and
# which rows become stronger than the call-string key's when the depth is left out.
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps1
pid=$(cat $H/big.pid)
while kill -0 $pid 2>/dev/null; do sleep 15; done
for f in off i011; do
  bash $R $H/big/e2fsck.$f.nodepth $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc $f nodepth -ae-context-depth=4
done
