#!/bin/bash
# Print-only: attribute A's T1 visit increase (ps22 = ps21 + bits_kept_going counter).
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps22 AE_MEMO_INPUT_KEY=1 AE_MEMO_INFLIGHT=1 AE_PRE_SPARE=1 AE_PRE_INDIRECT=1 AE_ROUTES_META_THREAD=1 AE_FACET_REUSE=1 AE_WPO_A=1
S=$H/wa/kg/summary
one() { local n=$1 bc=$2; shift 2; o=$H/wa/kg/$n
  THREADS=1 bash $R $o $bc off on "$@"
  cmp -s $H/wa/$n.a1.tsv $o.tsv && s=same_as_a1 || s=DIFF
  echo "$(date +%T) $n $(grep -o 'node_visits=[0-9]*' $o.err | head -1) $(grep -o 'AE_WPO_A head_steps.*' $o.err) $s" >> $S; }
one e2ps $P/ceiling-20261214/inputs/e2ps-4.34.bc
one barcode $P/ceiling-20261214/inputs/barcode-0.96.bc
one udlfb $L/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc
one e2fsck $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc -ae-context-depth=4
echo "$(date +%T) done" >> $S
