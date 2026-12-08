#!/bin/bash
# Room #3033/#3037/#3045/#3076: the component memo key must include a select's
# condition and the reads of a node's conditional incoming edges
# (NodeScalarReads.h). Usage: run.sh <ae> <extapi> <out>.
# Expect buffer-overflow May at every buf[...] in main's loop, in all arms,
# with the memo on and off, and AE_READ_CHECK misses=0. Before the fix
# (parent of 000ada68) Box and impact-sz gave Safe with the memo on.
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
        for memo in true false; do
            stem=$out/$case.$arm.memo-$memo
            AE_READ_CHECK=1 "$ae" -ae-sparsity=sparse -stat=false "-extapi=$extapi" -ae-libc-values -ae-hosted-argv \
                -ae-getopt-bounds -ae-strlen-bound -ae-summary-cache=false -ae-loop-address-growth=2 \
                -ae-reach-error-queries -overflow=true -null-deref=true \
                "-ae-component-memo=$memo" ${rel[@]+"${rel[@]}"} \
                "-ae-query-ledger=$stem.tsv" "$out/$case.bc" > "$stem.log" 2>&1
            printf '%s %s memo=%s: %s| %s\n' "$case" "$arm" "$memo" \
                "$(awk -F'\t' '$3 == "buffer-overflow" && $5 ~ /^main\|b3/ {printf "%s ", $4}' "$stem.tsv")" \
                "$(grep -h '^AE_READ_CHECK ' "$stem.log" || echo 'no read check')"
        done
    done
done
