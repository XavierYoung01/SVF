#!/bin/bash
# Usage: [CLANG=<clang matching the LLVM of the build>] run.sh <ae binary> <extapi.bc>. Builds the fixtures here with clang -O0 -g and compares the
# empty-overlay ledger (every memo hit refused) with v2.2 and with the memo off. Prints the P1 counters of the empty run.
set -u
here=$(cd "$(dirname "$0")" && pwd); bin=$1; extapi=$2; out=${OUT:-$(mktemp -d)}
clang=${CLANG:-clang}
flags=(-ae-sparsity=sparse -stat=false -extapi="$extapi" -ae-reach-error-queries -overflow=true -null-deref=true
       -ae-sparse-routes)
for src in "$here"/*.c; do
  name=$(basename "$src" .c)
  "$clang" -O0 -g -c -emit-llvm -Xclang -disable-O0-optnone -o "$out/$name.bc" "$src" || exit 1
  env AE_NONE=1 "$bin" "${flags[@]}" -ae-query-ledger="$out/$name.v22.tsv" "$out/$name.bc" > "$out/$name.v22.log" 2>&1
  env AE_ACT_EMPTY=1 AE_ACT_EMPTY_REFUSE_EVERY=1 "$bin" "${flags[@]}" -ae-query-ledger="$out/$name.empty.tsv" "$out/$name.bc" > "$out/$name.empty.log" 2>&1
  env AE_ACT_EMPTY=1 AE_NO_MEMO=1 "$bin" "${flags[@]}" -ae-query-ledger="$out/$name.nomemo.tsv" "$out/$name.bc" > "$out/$name.nomemo.log" 2>&1
  echo "$name: $(grep -h '^AE_ACT_EMPTY_P1' "$out/$name.empty.log")"
  for arm in v22 nomemo; do # compare kind, outcome and stable key
    if cmp -s <(cut -f3-5 "$out/$name.$arm.tsv" | sort) <(cut -f3-5 "$out/$name.empty.tsv" | sort); then
      echo "  ledger empty = $arm"
    else
      echo "  ledger empty != $arm"; diff <(cut -f3-5 "$out/$name.$arm.tsv" | sort) <(cut -f3-5 "$out/$name.empty.tsv" | sort) | head -5
    fi
  done
done
