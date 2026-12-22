#!/bin/bash
#SBATCH --account=pag
#SBATCH --partition=general
#SBATCH --qos=normal
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=16
#SBATCH --mem=48G
#SBATCH --gres=none
#SBATCH --exclusive=user
#SBATCH --time=03:00:00
#SBATCH --output=logs/facet-%j.log
# Nolan, Boss #7720: AE_FACET_REUSE timing. Same flags and base env as dvi2.sbatch (#7718): AE_MEMO_INPUT_KEY=1
# AE_MEMO_INFLIGHT=1 AE_S1_CENSUS=0, AE_I011 off. Baseline binary ae-$HASH (403689ac, the fix's branch point);
# fix binary ae-$CHASH (1cc8e227 = 403689ac + AE_FACET_REUSE, default off).
# Arms, rotated per repeat: i1 i8 = ICFG-WTO, baseline binary; b1 b8 = dep-order, baseline binary;
#                           f1 f8 = dep-order, fix binary with AE_FACET_REUSE=1; x1 = dep-order, fix binary, flag off.
# Every ledger is compared by key with b1 of the same repeat, and b1 with the first repeat's.
# Usage: sbatch --chdir=<m3-harness dir> --export=ALL,HASH=..,CHASH=..[,REPEATS=..][,ARMS=..] facet.sbatch <list> <run>
set -u
list=$1; run=$PWD/runs/$2; reps=${REPEATS:-"1 2 3 4 5"}; first=${reps%% *}
bin=$PWD/ae-${HASH:?HASH unset}; cbin=$PWD/ae-${CHASH:?CHASH unset}
for b in "$bin" "$cbin"; do [ -x "$b" ] || { echo "no binary $b"; exit 2; }; done
P=/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207; extapi=$P/pre-inputs/extapi.bc
mkdir -p "$run"; cp "$list" "$run/LIST"; cp "$0" "$run/SCRIPT" 2>/dev/null
{ hostname; nproc; lscpu | grep -E "Model name|^CPU\(s\)|Socket|Thread|L3|MHz"; free -g | head -2
  grep Cpus_allowed_list /proc/self/status; } > "$run/HOST" 2>&1
declare -A path kk; names=()
while read -r n p k; do [ -z "$n" ] || [ "${n:0:1}" = "#" ] && continue; names+=("$n"); path[$n]=$p; kk[$n]=${k:-inf}; done < "$list"
sha256sum "$bin" "$cbin" "$extapi" "${path[@]}" > "$run/SHA256"
common=(-ae-sparsity=sparse -stat=false "-extapi=$extapi" -ae-reach-error-queries -overflow=true -null-deref=true
        -ae-libc-values -ae-hosted-argv -ae-getopt-bounds -ae-strlen-bound -ae-summary-cache=false -ae-loop-address-growth=2
        -ae-sparse-routes -ae-component-memo-skip-shared-calls=false -ae-component-memo-skip-internal-calls=false
        -ae-component-memo-call-rule=false -field-limit=0 -widen-delay=1 -ae-string-model=coarse -ae-context-post=false
        -ae-recursive-top=on -ae-walk-markers=false)
base_env=(AE_ACT_EMPTY=1 AE_ENTRY_CALLER=1 AE_OVL=1 AE_OVL_STRICT=1 AE_MEMO_RET_PHASE=0 AE_D074=0
          AE_MEMO_INPUT_KEY=1 AE_MEMO_INFLIGHT=1 AE_S1_CENSUS=0)
echo "env ${base_env[*]} AE_PRE_THREADS=n [counters] $bin|$cbin ${common[*]} [-ae-dep-order] [-ae-context-depth=k]; reps=$reps names=${names[*]}" > "$run/ARM"
ulimit -s 65520 2>/dev/null
one() { # one <name> <rep> <arm>
  local name=$1 rep=$2 a=$3 out=$run/$1.r$2.$3 envs=("${base_env[@]}") b=$bin dep=() thr=1
  case $a in b*|f*|x*) dep=(-ae-dep-order) ;; esac
  case $a in *8) thr=8 ;; esac
  case $a in f*) b=$cbin; envs+=(AE_FACET_REUSE=1) ;; x*) b=$cbin ;; esac
  envs+=("AE_PRE_THREADS=$thr")
  local kf=(); [ "${kk[$name]}" != inf ] && kf=("-ae-context-depth=${kk[$name]}")
  local jobs; jobs=$(squeue -h -w "$(hostname -s)" -o '%u:%i:%C' 2>/dev/null | tr '\n' ' ')
  rm -f "$out.tsv"
  echo "$(date +%T) $name r$rep $a load=$(cut -d' ' -f1-3 /proc/loadavg) $jobs" >> "$run/cotenants.txt"
  env "${envs[@]}" /usr/bin/time -f "real=%e user=%U sys=%S maxrss_kb=%M" -o "$out.time" \
    timeout -k 30 3600 "$b" "${common[@]}" ${dep[@]+"${dep[@]}"} ${kf[@]+"${kf[@]}"} -ae-query-ledger="$out.tsv" "${path[$name]}" > "$out.out" 2> "$out.err"
  echo "rc=$?" > "$out.rc"
}
key() { awk -F'\t' 'NR>1{print $3"\t"$5"\t"$6"\t"$4}' "$1" | sort; }
compare() { [ -s "$1" ] && [ -s "$2" ] || { echo missing; return; }
  local n; n=$(diff <(key "$1") <(key "$2") | grep -c '^[<>]'); [ "$n" = 0 ] && echo equal || echo "DIFFER($n)"; }
arms=(${ARMS:-i1 b1 f1 i8 b8 f8 x1}); extra=()
for rep in $reps; do
  s=$(( (rep - 1) * 2 % ${#arms[@]} )); order=("${arms[@]:$s}" "${arms[@]:0:$s}")
  for name in "${names[@]}"; do
    for a in "${order[@]}"; do one "$name" "$rep" "$a"; done
    [ "$rep" = "$first" ] && for a in ${extra[@]+"${extra[@]}"}; do one "$name" "$rep" "$a"; done
    for a in "${arms[@]}" $([ "$rep" = "$first" ] && echo ${extra[@]+"${extra[@]}"}); do out=$run/$name.r$rep.$a
      ph=$(grep -o 'setup_s=[0-9.]*\|phase_s=[0-9.]*' "$out.err" | head -2 | tr '\n' ' ')
      st=$(grep -o 'AE_EXACT_MEMO hits=[0-9]* misses=[0-9]*' "$out.err" | head -1)
      nv=$(grep -o 'AE_FACET_REUSE.*' "$out.err" | head -1 | tr ' ' ',')
      echo "$name r$rep $a $(cat "$out.rc") $(tail -1 "$out.time") $ph ${st#AE_EXACT_MEMO } $nv vs-b1=$(compare "$run/$name.r$rep.b1.tsv" "$out.tsv")" >> "$run/summary.txt"
    done
    [ "$rep" != "$first" ] && echo "$name r$rep b1 vs-r$first=$(compare "$run/$name.r$first.b1.tsv" "$run/$name.r$rep.b1.tsv")" >> "$run/summary.txt"
  done
done
echo done
