#!/bin/bash
# Run the D-086 tiny cases (EXPECTED.md) into $1 (holding <case>.bc, built with mem2reg) under flag $2 (off|i011),
# then print the memo counts and compare every ledger with the call-string key's.
R0=$0
R=$(cd "$(dirname "$R0")" && pwd)/run.sh; cd "$1" || exit 1
F=${2:-off}
rm -f -- *.$F.*.err *.$F.*.out *.$F.*.pid ./*.$F.*.tsv
for c in wrap3 alt; do for k in off on check; do bash "$R" "$PWD/$c.$F.$k" $c.bc $F $k; done; done
for c in depth depthleaf; do for k in off on nodepth check; do bash "$R" "$PWD/$c.$F.$k" $c.bc $F $k -ae-context-depth=3; done; done
grep -h ' done ' driver.log | grep "\.$F\." | grep -v 'rc=0' | sed "s#$PWD/##"
for f in *.$F.*.err; do
  echo "$f: $(grep -h 'AE_EXACT_MEMO hits\|AE_MEMO_INPUT_KEY\|AE_EXACT_MEMO_CHECK' "$f" | sed 's/stored.*node_visits/... node_visits/; s/no_exit=0//; s/AE_EXACT_MEMO_CHECK by_table//; s/AE_MEMO_INPUT_KEY//' | tr '\n' ' ')"
done
for c in wrap3 alt depth depthleaf; do
  for k in on check nodepth; do
    [ -f $c.$F.$k.tsv ] || continue
    if cmp -s $c.$F.off.tsv $c.$F.$k.tsv; then echo "$c $F $k: ledger identical to off"
    else echo "$c $F $k: DIFFERS"; diff <(cut -f3,4,6 $c.$F.off.tsv) <(cut -f3,4,6 $c.$F.$k.tsv); fi
  done
  echo "  rows ($c $F off): $(awk -F'\t' 'NR>1 && $3!="null-dereference" {print $3, $4, $6}' $c.$F.off.tsv | sed 's/, "cl".*//; s/{ "ln"://' | tr '\n' ';')"
done
