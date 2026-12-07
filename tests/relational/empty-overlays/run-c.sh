#!/bin/bash
# Usage: [CLANG=<clang matching the LLVM of the build>] run-c.sh <ae binary> <extapi.bc>. Option C fixture: the
# entry-caller ledger under empty overlays with C, memo on and off, and v2.x for comparison. Prints the C memo
# counter (split_refused) and the outcome of the two queries the fixture is about.
set -u
here=$(cd "$(dirname "$0")" && pwd); bin=$1; extapi=$2; out=${OUT:-$(mktemp -d)}
clang=${CLANG:-clang}
flags=(-ae-sparsity=sparse -stat=false -extapi="$extapi" -ae-reach-error-queries -overflow=true -null-deref=true
       -ae-sparse-routes)
name=entry-caller
"$clang" -O0 -g -c -emit-llvm -Xclang -disable-O0-optnone -o "$out/$name.bc" "$here/$name.c" || exit 1
env AE_NONE=1 "$bin" "${flags[@]}" -ae-query-ledger="$out/$name.v2.tsv" "$out/$name.bc" > "$out/$name.v2.log" 2>&1
env AE_ACT_EMPTY=1 AE_ENTRY_CALLER=1 "$bin" "${flags[@]}" -ae-query-ledger="$out/$name.c.tsv" "$out/$name.bc" > "$out/$name.c.log" 2>&1
env AE_ACT_EMPTY=1 AE_ENTRY_CALLER=1 AE_NO_MEMO=1 "$bin" "${flags[@]}" -ae-query-ledger="$out/$name.cnomemo.tsv" "$out/$name.bc" > "$out/$name.cnomemo.log" 2>&1
echo "$name: $(grep -aho 'AE_MEMO_M4.*' "$out/$name.c.log")"
for arm in v2 c cnomemo; do
  echo "  $arm: $(awk -F'\t' '$3=="buffer-overflow" && $6 ~ /"ln": (19|28),/ {split($6, s, "\"ln\": "); split(s[2], l, ","); printf "line %s %s; ", l[1], $4}' "$out/$name.$arm.tsv")"
done
if cmp -s <(cut -f3-5 "$out/$name.c.tsv" | sort) <(cut -f3-5 "$out/$name.cnomemo.tsv" | sort); then
  echo "  ledger c = cnomemo"
else
  echo "  ledger c != cnomemo"; diff <(cut -f3-5 "$out/$name.cnomemo.tsv" | sort) <(cut -f3-5 "$out/$name.c.tsv" | sort) | head -5
fi
