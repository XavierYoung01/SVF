#!/bin/bash
# In-flight wait tiny cases (Boss #7644). Per case and flag: t1 key on, t1 old key, then R stress runs at t8 with the
# in-flight wait off and on, and R at t2 with it on. Writes <case>.<flag>.<arm>.<i>.{tsv,out,err} under $D.
D=${D:-/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps/tiny}
H=$(cd "$(dirname "$0")" && pwd)
export BIN=${BIN:-/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/bin/ae-memokey-ps5}
R=${R:-10}
c=$1
for f in off i011; do
  THREADS=1 $H/run.sh $D/$c.$f.t1on.0 $D/$c.bc $f on
  THREADS=1 $H/run.sh $D/$c.$f.t1old.0 $D/$c.bc $f off
  THREADS=1 AE_MEMO_INFLIGHT=1 $H/run.sh $D/$c.$f.t1fl.0 $D/$c.bc $f on
  for i in $(seq 1 $R); do
    AE_PRE_STRESS=100 THREADS=8 $H/run.sh $D/$c.$f.t8nofl.$i $D/$c.bc $f on
    AE_PRE_STRESS=100 THREADS=8 AE_MEMO_INFLIGHT=1 $H/run.sh $D/$c.$f.t8fl.$i $D/$c.bc $f on
    AE_PRE_STRESS=100 THREADS=2 AE_MEMO_INFLIGHT=1 $H/run.sh $D/$c.$f.t2fl.$i $D/$c.bc $f on
    AE_PRE_STRESS=100 THREADS=8 AE_MEMO_INFLIGHT=1 $H/run.sh $D/$c.$f.t8flold.$i $D/$c.bc $f off
  done
done
echo "$c finished" >> $D/fl.done
