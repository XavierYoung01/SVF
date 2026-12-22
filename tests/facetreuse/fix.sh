#!/bin/bash
# Nolan, Boss #7720: AE_FACET_REUSE on vs off, dep T1/T8. Usage: fix.sh <outdir> <name> <bc> [extra]
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
R=$P/../worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/${PBIN:-ae-facet-reuse1} AE_MEMO_INFLIGHT=1 AE_S1_CENSUS=0
out=$1; name=$2; bc=$3; shift 3
for t in 1 8; do
  THREADS=$t bash $R $out/$name.t$t.off $bc off on "$@"
  THREADS=$t AE_FACET_REUSE=1 bash $R $out/$name.t$t.on $bc off on "$@"
done
