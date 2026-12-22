#!/bin/bash
# D-086 (Boss #7598): paper configuration (v22 d1 flags, AE_D074=0; THREADS=n sets AE_PRE_THREADS, default 1), 600 s cap.
# Usage: run.sh <outdir/tag> <bc> <off|i011> <key: off|on|nodepth|check> [extra flag ...]
#   key off: trunk's call-string key; on: AE_MEMO_INPUT_KEY=1; nodepth: the unsound control; check: on plus
#   AE_EXACT_MEMO_CHECK (hits re-run and compared); memooff: AE_EXACT_MEMO=0.
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
BIN=${BIN:-$P/bin/ae-memokey-ps1}
tag=$1; bc=$2; flag=$3; key=$4; shift 4
FLAGS=(-ae-sparsity=sparse -stat=false -extapi=$P/mem-20261219/inputs/extapi.bc -ae-reach-error-queries -overflow=true -null-deref=true -ae-libc-values -ae-hosted-argv -ae-getopt-bounds -ae-strlen-bound -ae-summary-cache=false -ae-loop-address-growth=2 -ae-sparse-routes -ae-component-memo-skip-shared-calls=false -ae-component-memo-skip-internal-calls=false -ae-component-memo-call-rule=false -field-limit=0 -widen-delay=1 -ae-string-model=coarse -ae-context-post=false -ae-recursive-top=${RECTOP:-on} -ae-dep-order -ae-walk-markers=false)
CENV=(AE_ACT_EMPTY=1 AE_ENTRY_CALLER=1 AE_OVL=1 AE_OVL_STRICT=1); extra=("$@")
ENV=(); [ "$flag" = i011 ] && ENV+=(AE_I011=1)
case $key in
  off) ;;
  on) ENV+=(AE_MEMO_INPUT_KEY=1) ;;
  nodepth) ENV+=(AE_MEMO_INPUT_KEY=nodepth) ;;
  check) ENV+=(AE_MEMO_INPUT_KEY=1 AE_EXACT_MEMO_CHECK=1) ;;
  checkoff) ENV+=(AE_EXACT_MEMO_CHECK=1) ;;
  memooff) ENV+=(AE_EXACT_MEMO=0) ;;
  *) echo "bad key $key"; exit 2 ;;
esac
ulimit -s 65520
echo "$(date +%T) $tag start $flag $key t=${THREADS:-1} extra=${extra[*]} bin=$(basename $BIN) load=$(sysctl -n vm.loadavg)" >> $(dirname $tag)/driver.log
env "${CENV[@]}" AE_MEMO_RET_PHASE=0 AE_PRE_THREADS=${THREADS:-1} AE_D074=0 "${ENV[@]}" \
  /usr/bin/time -l $BIN "${FLAGS[@]}" "${extra[@]}" -ae-query-ledger=$tag.tsv $bc > $tag.out 2> $tag.err &
pid=$!; echo $pid > $tag.pid
for i in $(seq 1 600); do kill -0 $pid 2>/dev/null || break; sleep 1; done
if kill -0 $pid 2>/dev/null; then
  child=$(pgrep -P $pid | head -1); [ -n "$child" ] && kill $child; sleep 2; kill $pid 2>/dev/null
  echo "$(date +%T) $tag TIMEOUT 600s" >> $(dirname $tag)/driver.log
else
  wait $pid; rc=$?
  echo "$(date +%T) $tag done rc=$rc $(grep -m1 ' real' $tag.err)" >> $(dirname $tag)/driver.log
fi
