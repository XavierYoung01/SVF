#!/bin/bash
# D-086 (Boss #7598): 5 programs, paper flags (k=inf; e2fsck k=4) x {flag-off trunk, AE_I011=1} x
# {key off (call string), key on (AE_MEMO_INPUT_KEY=1)}, then the exact memo off (AE_EXACT_MEMO=0) for the
# "memo on never stronger per row" check. Two lanes; visits only (load is high).
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps1
prog() { # name bc keys [extra]
  n=$1; bc=$2; keys=$3; shift 3
  for f in off i011; do for k in $keys; do bash $R $H/big/$n.$f.$k $bc $f $k "$@"; done; done
}
E2FSCK=$B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc
small() { # keys
  prog e2ps $P/ceiling-20261214/inputs/e2ps-4.34.bc "$1"
  prog panel $L/32_7a_cilled_linux-3.8-rc1-drivers--staging--panel--panel.ko-main.cil.out.bc "$1"
  prog barcode $P/ceiling-20261214/inputs/barcode-0.96.bc "$1"
  prog udlfb $L/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc "$1"
}
( prog e2fsck $E2FSCK "off on" -ae-context-depth=4; prog e2fsck $E2FSCK memooff -ae-context-depth=4 ) &
( small "off on"; small memooff ) &
wait
echo "$(date +%T) all done" >> $H/big/driver.log
