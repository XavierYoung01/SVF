#!/bin/bash
# AE_PRE_INDIRECT tiny cases (Boss #7697 item 1). Per case and flag: t1 reference (flag off), t1/t2/t8 with the
# flag (R stress runs at t2 and t8), t8 old key with the flag. Key on and the in-flight wait on throughout.
D=${D:-/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps/ind}
H=$(cd "$(dirname "$0")" && pwd)
export BIN=${BIN:-/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/bin/ae-memokey-ps11}
export AE_MEMO_INFLIGHT=1 AE_PRE_INDIRECT_LIST=1
R=${R:-10}
c=$1
for f in off i011; do
  THREADS=1 $H/run-rectop.sh $D/$c.$f.ref.0 $D/$c.bc $f on
  THREADS=1 AE_PRE_INDIRECT=1 $H/run-rectop.sh $D/$c.$f.t1.0 $D/$c.bc $f on
  for i in $(seq 1 $R); do
    AE_PRE_STRESS=100 THREADS=2 AE_PRE_INDIRECT=1 $H/run-rectop.sh $D/$c.$f.t2.$i $D/$c.bc $f on
    AE_PRE_STRESS=100 THREADS=8 AE_PRE_INDIRECT=1 $H/run-rectop.sh $D/$c.$f.t8.$i $D/$c.bc $f on
  done
  AE_PRE_STRESS=100 THREADS=8 AE_PRE_INDIRECT=1 $H/run-rectop.sh $D/$c.$f.t8old.0 $D/$c.bc $f off
done
echo "$c finished" >> $D/ind-rectop.done
