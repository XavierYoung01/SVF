#!/bin/bash
# In-flight ancestor fix (ps15): regress both flags with every new flag on, then barcode/panel/e2fsck with
# AE_PRE_INDIRECT=1 AE_PRE_SPARE=1 at t8 (counts and ledgers; Mac times are not used).
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
BIN15=$P/bin/ae-memokey-ps15
E=(AE_MEMO_INPUT_KEY=1 AE_MEMO_INFLIGHT=1 AE_PRE_SPARE=1 AE_PRE_INDIRECT=1 AE_ROUTES_META_THREAD=1)
bash $H/rg.sh m8fx $BIN15 "${E[@]}"
bash $H/rg.sh m8fxi011 $BIN15 "${E[@]}" AE_I011=1
mkdir -p $H/fx
for t in m8fx:m6sx m8fxi011:m6sxi011; do a=${t%%:*}; b=${t##*:}
  n=$(cd $H/out.$a && find . -name '*.tsv' | wc -l); d=$(diff -rq $H/out.$b $H/out.$a | grep -c '\.tsv')
  echo "$(date +%T) regress $a vs $b: tsv=$n differing_tsv=$d" >> $H/fx/summary; done
export BIN=$BIN15 AE_MEMO_INFLIGHT=1
one() { # name bc flag reps extra...
  local n=$1 bc=$2 f=$3 reps=$4; shift 4
  THREADS=1 bash $R $H/fx/$n.$f.ref $bc $f on "$@"
  echo "$(date +%T) $n $f t1 $(grep -o 'misses=[0-9]*' $H/fx/$n.$f.ref.err | head -1) $(grep -o 'node_visits=[0-9]*' $H/fx/$n.$f.ref.err)" >> $H/fx/summary
  for i in $(seq 1 $reps); do
    o=$H/fx/$n.$f.b8.$i
    THREADS=8 AE_PRE_INDIRECT=1 AE_PRE_SPARE=1 bash $R $o $bc $f on "$@"
    cmp -s $H/fx/$n.$f.ref.tsv $o.tsv && s=equal || s=DIFF
    echo "$(date +%T) $n $f b8 $i $(grep -o 'misses=[0-9]*' $o.err | head -1) $(grep -o 'node_visits=[0-9]*' $o.err) $(grep -o 'skip_ancestor=[0-9]*' $o.err) $(grep -o 'wait_hits=[0-9]*' $o.err) $s" >> $H/fx/summary
  done
}
for f in off i011; do
  one barcode $P/ceiling-20261214/inputs/barcode-0.96.bc $f 5
  one panel $L/32_7a_cilled_linux-3.8-rc1-drivers--staging--panel--panel.ko-main.cil.out.bc $f 3
done
for f in off i011; do one e2fsck $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc $f 1 -ae-context-depth=4; done
echo "$(date +%T) all done" >> $H/fx/summary
