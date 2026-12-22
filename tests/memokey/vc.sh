#!/bin/bash
# Boss #7735: per-function visits, barcode off, t1 against b8 (AE_PRE_INDIRECT=1 AE_PRE_SPARE=1), ps16; and t1 check mode.
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps16 AE_MEMO_INFLIGHT=1 AE_VISIT_COUNTS=1
bc=$P/ceiling-20261214/inputs/barcode-0.96.bc
THREADS=1 bash $R $H/vc/barcode.off.t1 $bc off on
for i in 1 2 3; do THREADS=8 AE_PRE_INDIRECT=1 AE_PRE_SPARE=1 bash $R $H/vc/barcode.off.b8.$i $bc off on; done
for i in 1 2; do THREADS=8 AE_PRE_INDIRECT=1 bash $R $H/vc/barcode.off.x8.$i $bc off on; done
THREADS=1 bash $R $H/vc/barcode.off.check $bc off check
echo done >> $H/vc/done
