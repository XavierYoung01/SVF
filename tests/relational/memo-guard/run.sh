#!/bin/bash
# Room #3033/#3037/#3045: component memo key must include select conditions
# and the guards of a phi's incoming edges. Usage: run.sh <ae> <extapi> <out>.
# Expect buffer-overflow May at every buf[...] in main's loop, in all arms,
# with -ae-component-memo-guard-inputs on; with it off, Box gives Safe.
set -euo pipefail
ae=$1 extapi=$2 out=$3
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
clang -g -O0 -fno-builtin -emit-llvm -c "$here/select.c" -o "$out/select.bc"
clang -g -O0 -Xclang -disable-O0-optnone -fno-builtin -emit-llvm -c "$here/phi-pick.c" -o "$out/phi-pick.bc"
opt -passes=mem2reg "$out/phi-pick.bc" -o "$out/phi-pick.bc"
clang -g -O0 -fno-builtin -emit-llvm -c "$here/phi.c" -o "$out/phi-main.bc"
llvm-link "$out/phi-main.bc" "$out/phi-pick.bc" -o "$out/phi.bc"
for case in select phi; do
    for arm in box-sparse lduet-sz impact-sz; do
        rel=()
        case $arm in
            lduet-sz) rel=(-ae-relational -ae-relational-post -ae-alloc-size -ae-duet-pack-width=2000000000
                          -ae-relational-packing=legacy-duet-capped) ;;
            impact-sz) rel=(-ae-relational -ae-relational-post -ae-alloc-size -ae-relational-packing=impact) ;;
        esac
        for guard in false true; do
            stem=$out/$case.$arm.$guard
            "$ae" -ae-sparsity=sparse -stat=false "-extapi=$extapi" -ae-libc-values -ae-hosted-argv \
                -ae-getopt-bounds -ae-strlen-bound -ae-summary-cache=false -ae-loop-address-growth=2 \
                -ae-reach-error-queries -overflow=true -null-deref=true \
                "-ae-component-memo-guard-inputs=$guard" ${rel[@]+"${rel[@]}"} \
                "-ae-query-ledger=$stem.tsv" "$out/$case.bc" > "$stem.log" 2>&1
            printf '%s %s guard=%s: %s\n' "$case" "$arm" "$guard" \
                "$(awk -F'\t' '$3 == "buffer-overflow" && $5 ~ /^main\|b3/ {printf "%s ", $4}' "$stem.tsv")"
        done
    done
done
