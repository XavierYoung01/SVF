#!/bin/bash
# Boss #7780 option A (AE_WPO_A=1), ps21: regress (all modes, paper flag set + facet) against fr1 (A off, ps19);
# W5 checker on the five programs; then T1 and T8 ledgers against fr/<p>.k1 (A off, T1).
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
BIN21=$P/bin/ae-memokey-ps21
E=(AE_MEMO_INPUT_KEY=1 AE_MEMO_INFLIGHT=1 AE_PRE_SPARE=1 AE_PRE_INDIRECT=1 AE_ROUTES_META_THREAD=1 AE_FACET_REUSE=1)
S=$H/wa/summary; mkdir -p $H/wa
bash $H/rg.sh wa1 $BIN21 "${E[@]}" AE_WPO_A=1
n=$(cd $H/out.wa1 && find . -name '*.tsv' | wc -l); d=$(diff -rq $H/out.fr1 $H/out.wa1 | grep -c '\.tsv')
echo "$(date +%T) regress wa1 vs fr1: tsv=$n differing_tsv=$d" >> $S
diff -rq $H/out.fr1 $H/out.wa1 | grep '\.tsv' > $H/wa/regress-diff.txt
key() { awk -F'\t' 'NR>1{print $3"\t"$5"\t"$6"\t"$4}' "$1" | sort; }
export BIN=$BIN21 AE_MEMO_INFLIGHT=1 AE_PRE_SPARE=1 AE_PRE_INDIRECT=1 AE_ROUTES_META_THREAD=1 AE_FACET_REUSE=1 AE_WPO_A=1
one() { # name bc extra...
  local n=$1 bc=$2; shift 2
  AE_WPO_CHECK=exit THREADS=1 bash $R $H/wa/$n.chk $bc off on "$@"
  echo "$(date +%T) $n check $(grep -o 'w5_violations=.*' $H/wa/$n.chk.err) $(grep -o 'AE_WPO_A carried.*' $H/wa/$n.chk.err)" >> $S
  for a in a1:1 a8:8; do o=$H/wa/$n.${a%%:*}
    THREADS=${a##*:} bash $R $o $bc off on "$@"
    cmp -s $H/fr/$n.k1.tsv $o.tsv && s=identical || s="DIFF($(diff <(key $H/fr/$n.k1.tsv) <(key $o.tsv) | grep -c '^[<>]'))"
    echo "$(date +%T) $n ${a%%:*} rows=$(wc -l < $o.tsv) $(grep -o 'node_visits=[0-9]*' $o.err | head -1) $(grep -o 'AE_WPO_A head_steps.*' $o.err) $(grep -o 'AE_WPO_A route_stop_heads=[0-9]*' $o.err) $s" >> $S
  done
  cmp -s $H/wa/$n.a1.tsv $H/wa/$n.a8.tsv && echo "$(date +%T) $n a8 vs a1 identical" >> $S || echo "$(date +%T) $n a8 vs a1 DIFF" >> $S
}
one e2ps $P/ceiling-20261214/inputs/e2ps-4.34.bc
one panel $L/32_7a_cilled_linux-3.8-rc1-drivers--staging--panel--panel.ko-main.cil.out.bc
one barcode $P/ceiling-20261214/inputs/barcode-0.96.bc
one udlfb $L/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc
one e2fsck $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc -ae-context-depth=4
echo "$(date +%T) all done" >> $S
