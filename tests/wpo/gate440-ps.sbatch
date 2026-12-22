#!/bin/bash
#SBATCH --account=pag
#SBATCH --partition=general
#SBATCH --qos=normal
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=16
#SBATCH --mem=60G
#SBATCH --gres=none
#SBATCH --time=01:00:00
#SBATCH --output=logs/gate440-ps-%j.log
# Boss #7895 item 2 (gate) and item 3 (AE_WPO_A=0 on the new binary): ae-440013b9 = 424d46f3 + recTopCall binary search.
# Paper configuration (common424-ps.inc). Phase 1: the five programs at T1, loop-head rule on (a1) and off (a0,
# AE_WPO_A=0), all ten at once. Phase 2: the same at T8, one run at a time. Gate: every a1 ledger equals every rfb1/rfb8
# repeat of 424d46f3 in runs/memokey-fs2-ps-{b,a}, by key and byte for byte, and every rc is 0; else exit 1 (dependants
# never start). The a0 ledgers are compared with a1 of this job (key and bytes); they do not affect the exit code.
# Usage: sbatch --chdir=/mnt/scratch/PAG/yjw/projects/m3-harness-20261210 m4/gate440-ps.sbatch
set -u
source m4/common424-ps.inc
bin=$H/ae-440013b9; run=$H/runs/gate440-ps; mkdir -p "$run"; sha256sum "$bin" > "$run/SHA256"; hostname > "$run/HOST"
for l in "${progs[@]}"; do read -r n p k <<< "$l"
  one "$bin" "$run/$n.t1.a1" "$p" "$k" 1 & one "$bin" "$run/$n.t1.a0" "$p" "$k" 1 AE_WPO_A=0 & done; wait
for l in "${progs[@]}"; do read -r n p k <<< "$l"
  one "$bin" "$run/$n.t8.a1" "$p" "$k" 8; one "$bin" "$run/$n.t8.a0" "$p" "$k" 8 AE_WPO_A=0; done
fail=0
for t in 1 8; do for l in "${progs[@]}"; do read -r n p k <<< "$l"
  for a in a1 a0; do o=$run/$n.t$t.$a
    s="$n t$t $a $(cat "$o.rc") $(cat "$o.time") rows=$(($(wc -l < "$o.tsv") - 1)) wpo_line=[$(grep -c '^AE_WPO_A ' "$o.err")]"
    grep -q '^rc=0$' "$o.rc" || fail=1
    if [ $a = a1 ]; then
      for ref in $H/runs/memokey-fs2-ps-?/$n.r*.off.rfb$t.tsv; do r=$(basename "$ref" .tsv | sed "s/.*\.\(r[0-9]*\)\.off\.rfb$t/\1/")
        d=$(diff <(key "$ref") <(key "$o.tsv") | grep -c '^[<>]'); cmp -s "$ref" "$o.tsv" && b=same || { b=bytes-differ; fail=1; }
        [ "$d" = 0 ] || fail=1; s="$s vs-424-$r:key-diff=$d,$b"; done
    else
      d=$(diff <(key "$run/$n.t$t.a1.tsv") <(key "$o.tsv") | grep -c '^[<>]'); cmp -s "$run/$n.t$t.a1.tsv" "$o.tsv" && b=same || b=bytes-differ
      s="$s vs-a1:key-diff=$d,$b"
    fi
    echo "$s" >> "$run/summary.txt"; done; done; done
echo "gate: $([ $fail = 0 ] && echo PASS || echo FAIL)" >> "$run/summary.txt"
echo done; exit $fail
