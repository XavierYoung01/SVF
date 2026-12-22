#!/bin/bash
# AE_WPO_A tiny cases (Boss #7780): A off and on, paper flag set, T1, with AE_WPO_CHECK (print-only).
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
W=$P/dep-order/det/memokey-ps/wpo; mkdir -p $W/A
R=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/worktrees/c-ownwait-cand/tests/memokey/run.sh
export BIN=$P/bin/ae-memokey-ps21 AE_MEMO_INFLIGHT=1 AE_PRE_SPARE=1 AE_PRE_INDIRECT=1 AE_FACET_REUSE=1 AE_WPO_CHECK=1 AE_WPO_CHECK_PRINT=50
for c in twophi dowhile irred memloop listwalk chain chainreg chain12; do
  AE_WPO_A=0 bash $R $W/A/$c.off $W/$c.bc off on
  AE_WPO_A=1 bash $R $W/A/$c.on $W/$c.bc off on
  rows=$(cmp -s $W/A/$c.off.tsv $W/A/$c.on.tsv && echo identical || echo DIFF)
  echo "$c off: $(grep -o 'w5_violations=.*' $W/A/$c.off.err) $(grep -o 'node_visits=[0-9]*' $W/A/$c.off.err)" >> $W/A/summary
  echo "$c on:  $(grep -o 'w5_violations=.*' $W/A/$c.on.err) $(grep -o 'node_visits=[0-9]*' $W/A/$c.on.err) $(grep -o 'AE_WPO_A .*' $W/A/$c.on.err | tr '\n' ' ') rows=$rows" >> $W/A/summary
done
