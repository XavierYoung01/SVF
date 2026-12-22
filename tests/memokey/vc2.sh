#!/bin/bash
# Boss #7735: barcode off b8/t1 visits with the component memo off, and with the exact memo off (ps16, counts only).
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps16 AE_MEMO_INFLIGHT=1 AE_VISIT_COUNTS=1
bc=$P/ceiling-20261214/inputs/barcode-0.96.bc
THREADS=1 bash $R $H/vc/cm0.t1 $bc off on -ae-component-memo=false
for i in 1 2 3; do THREADS=8 AE_PRE_INDIRECT=1 AE_PRE_SPARE=1 bash $R $H/vc/cm0.b8.$i $bc off on -ae-component-memo=false; done
THREADS=1 bash $R $H/vc/em0.t1 $bc off memooff
for i in 1 2 3; do THREADS=8 AE_PRE_INDIRECT=1 AE_PRE_SPARE=1 bash $R $H/vc/em0.b8.$i $bc off memooff; done
for f in cm0 em0; do for i in 1 2 3; do cmp -s $H/vc/$f.t1.tsv $H/vc/$f.b8.$i.tsv && s=equal || s=DIFF
  echo "$f b8.$i $(grep -o 'node_visits=[0-9]*' $H/vc/$f.b8.$i.err) t1 $(grep -o 'node_visits=[0-9]*' $H/vc/$f.t1.err) $s" >> $H/vc/summary2; done; done
echo done >> $H/vc/done2
