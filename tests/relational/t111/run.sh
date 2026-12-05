#!/bin/bash
# T-111 regression: native relational packs must widen loop-carried phis.
# Usage: run.sh <ae binary> <extapi.bc> <clang dir>
set -euo pipefail
ae=$1; extapi=$2; bin=$3; here=$(cd "$(dirname "$0")" && pwd); out=$(mktemp -d)
fail=0
for p in probe probe2 probe3 ssa_loop_phi; do
  "$bin/clang" -S -emit-llvm -O0 -Xclang -disable-O0-optnone "$here/$p.c" -o "$out/$p.0.ll"
  "$bin/opt" -S -passes=mem2reg "$out/$p.0.ll" -o "$out/$p.ll"
  for arm in duet closure; do
    flags="-ae-relational -ae-relational-post -ae-relational-packing=legacy-duet-capped -ae-duet-pack-width=32"
    [ $arm = closure ] && flags="-ae-relational -ae-relational-post -ae-closure-packing -ae-closure-all-ops"
    log=$(timeout 60 "$ae" -ae-sparsity=sparse -stat=false -extapi="$extapi" -overflow=false -null-deref=false \
          -ae-reach-error-queries $flags -ae-query-ledger="$out/$p-$arm.tsv" "$out/$p.ll" 2>&1) || { echo "FAIL $p $arm: exit/timeout"; fail=1; continue; }
    echo "$log" | grep -q "AE_RELATIONAL_POST .* failed=0 " || { echo "FAIL $p $arm: Post"; fail=1; }
    while IFS=$'\t' read -r prog stable want note; do
      [ "$prog" = "$p" ] || continue
      got=$(awk -F'\t' -v s="$stable" '$5==s{print $4}' "$out/$p-$arm.tsv")
      [ "$got" = "$want" ] || { echo "FAIL $p $arm $stable: got $got want $want ($note)"; fail=1; }
    done < <(tail -n +2 "$here/expected.tsv")
  done
done
[ $fail = 0 ] && echo "T-111 regression: PASS"; exit $fail
