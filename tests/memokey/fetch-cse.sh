#!/bin/bash
# fetch.sh <run>: AE_ summary lines, summary.txt, cotenants.txt, times of a memokey-ps run into det/memokey-ps/cse/<run>/
O=(-o HostKeyAlias=login.cse.unsw.edu.au -o HostName=129.94.209.222)
run=$1; L=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps/cse/$run
mkdir -p $L
timeout 120 ssh "${O[@]}" cse "cd /mnt/scratch/PAG/yjw/projects/m3-harness-20261210/runs/$run && for f in *.err; do echo \"== \${f%.err} \$(cat \${f%.err}.rc) \$(tail -1 \${f%.err}.time)\"; grep -E '^AE_(PRE_STATS|EXACT_MEMO|MEMO_INPUT_KEY|MEMO_INFLIGHT|PHASE|PRE_SPAN|PRE_LOOPSPAN|PRE_DUG|ACT_EMPTY |OVL_STATS)' \$f; done > /tmp/ps-ae-$run.txt; tar -czf /tmp/ps-$run.tgz summary.txt cotenants.txt HOST ARM SHA256 LIST -C /tmp ps-ae-$run.txt" && timeout 120 scp "${O[@]}" -q cse:/tmp/ps-$run.tgz $L/ && tar -xzf $L/ps-$run.tgz -C $L && rm $L/ps-$run.tgz && ls $L && wc -l $L/ps-ae-$run.txt
