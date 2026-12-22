#!/bin/bash
# Boss #7621 item 2, Mac correctness only (loaded machine, no times): ledgers across AE_PRE_THREADS with the input key on.
# Usage: thr.sh <name> <bc> [extra flags]   runs flag off and AE_I011=1, threads 1 2 4 8, key on, binary ae-memokey-ps3.
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps3
n=$1; bc=$2; shift 2
mkdir -p $H/thr
for f in off i011; do for t in 1 2 4 8; do
  THREADS=$t bash $R $H/thr/$n.$f.on.t$t $bc $f on "$@"
done; done
echo "$(date +%T) $n all done" >> $H/thr/driver.log
