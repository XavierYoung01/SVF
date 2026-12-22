#!/bin/bash
# ind_sib (barcode b8 extra visits): per flag, t1 reference, then R stress runs at t2 and t8 with AE_PRE_INDIRECT=1
# and AE_PRE_SPARE=1 (key and wait on). Prints skip_ancestor, misses and ledger equality per run.
D=${D:-/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps/sib}
H=$(cd "$(dirname "$0")" && pwd)
export BIN=${BIN:?binary} AE_MEMO_INFLIGHT=1
R=${R:-20}; c=${C:-ind_sib}; tag=${TAG:-$(basename $BIN)}
for f in off i011; do
  THREADS=1 $H/run.sh $D/$c.$tag.$f.ref $D/$c.bc $f on
  for i in $(seq 1 $R); do for t in 2 8; do
    o=$D/$c.$tag.$f.t$t.$i
    AE_PRE_STRESS=100 THREADS=$t AE_PRE_INDIRECT=1 AE_PRE_SPARE=1 $H/run.sh $o $D/$c.bc $f on
    cmp -s $D/$c.$tag.$f.ref.tsv $o.tsv && s=equal || s=DIFF
    echo "$tag $f t$t $i $(grep -o 'misses=[0-9]*' $o.err | head -1) $(grep -o 'skip_ancestor=[0-9]*' $o.err) $(grep -o 'wait_hits=[0-9]*' $o.err) $s" >> $D/summary
  done; done
done
echo "$tag $c finished" >> $D/summary
