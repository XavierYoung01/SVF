#!/bin/bash
# Boss #7769: merged binary ps19 (3bdb8488 = a41e5866 + Nolan's AE_FACET_REUSE 1cc8e227). Flag off only (D-089).
# 1. regress, all modes, paper flag set without and with AE_FACET_REUSE=1 (byte-identical expected), and the
#    no-facet run against m8fx (ps15, same flag set; later commits are print-only).
# 2. five programs, paper flags (e2fsck k=4): T1 without facet reuse is the reference; T1 and T8 with it must equal it.
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
L=$B/bench-select/bc/SVC/ldv-consumption
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
BIN19=$P/bin/ae-memokey-ps19
E=(AE_MEMO_INPUT_KEY=1 AE_MEMO_INFLIGHT=1 AE_PRE_SPARE=1 AE_PRE_INDIRECT=1 AE_ROUTES_META_THREAD=1)
S=$H/fr/summary; mkdir -p $H/fr
bash $H/rg.sh fr0 $BIN19 "${E[@]}"
bash $H/rg.sh fr1 $BIN19 "${E[@]}" AE_FACET_REUSE=1
for t in fr1:fr0 fr0:m8fx; do a=${t%%:*}; b=${t##*:}
  n=$(cd $H/out.$a && find . -name '*.tsv' | wc -l); d=$(diff -rq $H/out.$b $H/out.$a | grep -c '\.tsv')
  echo "$(date +%T) regress $a vs $b: tsv=$n differing_tsv=$d" >> $S; done
export BIN=$BIN19 AE_MEMO_INFLIGHT=1 AE_PRE_SPARE=1 AE_PRE_INDIRECT=1 AE_ROUTES_META_THREAD=1
one() { # name bc extra...
  local n=$1 bc=$2; shift 2
  THREADS=1 bash $R $H/fr/$n.k1 $bc off on "$@"
  for a in f1:1 f8:8; do o=$H/fr/$n.${a%%:*}
    THREADS=${a##*:} AE_FACET_REUSE=1 bash $R $o $bc off on "$@"
    cmp -s $H/fr/$n.k1.tsv $o.tsv && s=equal || s=DIFF
    echo "$(date +%T) $n ${a%%:*} rows=$(wc -l < $o.tsv) $(grep -o 'node_visits=[0-9]*' $o.err | head -1) $(grep -m1 -o 'AE_FACET_REUSE hits=[0-9]* misses=[0-9]*' $o.err) $s" >> $S
  done
}
one e2ps $P/ceiling-20261214/inputs/e2ps-4.34.bc
one panel $L/32_7a_cilled_linux-3.8-rc1-drivers--staging--panel--panel.ko-main.cil.out.bc
one barcode $P/ceiling-20261214/inputs/barcode-0.96.bc
one udlfb $L/32_7a_cilled_linux-3.8-rc1-drivers--video--udlfb.ko-main.cil.out.bc
one e2fsck $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc -ae-context-depth=4
echo "$(date +%T) all done" >> $S
