#!/bin/bash
# D-086 (Boss #7598) step 4: wall times in a quiet window, minimum of 3, key off vs on, both flags. One run at a
# time; each run waits until the 1-minute load is below $MAXLOAD (default 3) and logs the load it started at.
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps1
MAXLOAD=${MAXLOAD:-3}
quiet() { while :; do l=$(sysctl -n vm.loadavg | awk '{print $2}'); awk -v l=$l -v m=$MAXLOAD 'BEGIN{exit !(l<m)}' && return; sleep 30; done; }
one() { # name bc extra...
  n=$1; bc=$2; shift 2
  for rep in 1 2 3; do for f in off i011; do for k in off on; do
    quiet; bash $R $H/timing/$n.$f.$k.r$rep $bc $f $k "$@"
  done; done; done
}
one e2ps $P/ceiling-20261214/inputs/e2ps-4.34.bc
one panel $L/32_7a_cilled_linux-3.8-rc1-drivers--staging--panel--panel.ko-main.cil.out.bc
one barcode $P/ceiling-20261214/inputs/barcode-0.96.bc
one udlfb $L/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc
one e2fsck $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc -ae-context-depth=4
echo "$(date +%T) timing all done" >> $H/timing/driver.log
