#!/bin/bash
# D-086 (Boss #7598): whole regress suite, all modes, one binary as AE/AE_C/AE_D, in a private worktree (regress-ps).
# Usage: rg.sh <tag> <binary> [K=V ...]   env assignments are exported for every case (e.g. AE_MEMO_INPUT_KEY=1).
D=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/regress-ps
tag=$1; B=$2; shift 2
for kv in "$@"; do export "$kv"; done
cd $R
echo "$(date +%T) $tag start env=[$*] load=$(sysctl -n vm.loadavg)" >> $D/regress.summary
AE=$B AE_C=$B AE_D=$B python3 run.py > $D/regress.$tag.log 2>&1
echo "$(date +%T) $tag rc=$? env=[$*] $(tail -1 $D/regress.$tag.log | cut -c1-240)" >> $D/regress.summary
rm -rf $D/out.$tag; cp -r out $D/out.$tag
