#!/bin/bash
# AE_PRE_SPARE tiny cases (Boss #7697 item 2). Per case and flag: t1 reference without spares, then R stress runs at
# t2 and t8 with spares (key on, in-flight wait on), and R at t8 with spares and AE_PRE_INDIRECT=1.
D=${D:?D unset}
H=$(cd "$(dirname "$0")" && pwd)
export BIN=${BIN:-/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/bin/ae-memokey-ps12}
export AE_MEMO_INFLIGHT=1 AE_PRE_IDLE=1
R=${R:-10}
c=$1
for f in off i011; do
  THREADS=1 $H/run.sh $D/$c.$f.ref.0 $D/$c.bc $f on
  for i in $(seq 1 $R); do
    AE_PRE_STRESS=100 THREADS=2 AE_PRE_SPARE=1 $H/run.sh $D/$c.$f.s2.$i $D/$c.bc $f on
    AE_PRE_STRESS=100 THREADS=8 AE_PRE_SPARE=1 $H/run.sh $D/$c.$f.s8.$i $D/$c.bc $f on
    AE_PRE_STRESS=100 THREADS=8 AE_PRE_SPARE=1 AE_PRE_INDIRECT=1 $H/run.sh $D/$c.$f.sx8.$i $D/$c.bc $f on
  done
done
