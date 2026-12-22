#!/bin/bash
# Boss #7697 item 4: AE_ROUTES_META_THREAD=1 (lifetime/size routes on a second thread). Mac: ledgers and the
# AE_ROUTES_META_THREAD / AE_ROUTES_SPLIT lines only; times go to CSE. Binary ps14.
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
BIN14=$P/bin/ae-memokey-ps14
E=(AE_MEMO_INPUT_KEY=1 AE_MEMO_INFLIGHT=1 AE_PRE_SPARE=1 AE_PRE_INDIRECT=1)
bash $H/rg.sh m7rt $BIN14 "${E[@]}" AE_ROUTES_META_THREAD=1
bash $H/rg.sh m7rti011 $BIN14 "${E[@]}" AE_ROUTES_META_THREAD=1 AE_I011=1
for t in m7rt:m6sx m7rti011:m6sxi011; do a=${t%%:*}; b=${t##*:}
  n=$(cd $H/out.$a && find . -name '*.tsv' | wc -l); d=$(diff -rq $H/out.$b $H/out.$a | grep -c '\.tsv')
  echo "$(date +%T) regress $a vs $b: tsv=$n differing_tsv=$d" >> $H/rt/summary; done
export BIN=$BIN14 AE_MEMO_INFLIGHT=1 AE_PRE_SPARE=1 AE_PRE_INDIRECT=1 AE_ROUTES_SPLIT=1
one() { # name bc flag extra...
  local n=$1 bc=$2 f=$3; shift 3
  THREADS=1 bash $R $H/rt/$n.$f.ref $bc $f on "$@"
  THREADS=1 AE_ROUTES_META_THREAD=1 bash $R $H/rt/$n.$f.m1 $bc $f on "$@"
  THREADS=8 AE_ROUTES_META_THREAD=1 bash $R $H/rt/$n.$f.m8 $bc $f on "$@"
  for a in m1 m8; do
    if cmp -s $H/rt/$n.$f.ref.tsv $H/rt/$n.$f.$a.tsv; then s=equal; else s=DIFF; fi
    echo "$(date +%T) $n $f $a vs ref: $s rows=$(wc -l < $H/rt/$n.$f.$a.tsv) $(grep -h AE_ROUTES_META_THREAD $H/rt/$n.$f.$a.err)" >> $H/rt/summary
  done
}
mkdir -p $H/rt
for f in off i011; do
  one barcode $P/ceiling-20261214/inputs/barcode-0.96.bc $f
  one panel $L/32_7a_cilled_linux-3.8-rc1-drivers--staging--panel--panel.ko-main.cil.out.bc $f
  one udlfb $L/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc $f
  one e2ps $P/ceiling-20261214/inputs/e2ps-4.34.bc $f
done
for f in off i011; do one e2fsck $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc $f -ae-context-depth=4; done
echo "$(date +%T) all done" >> $H/rt/summary
