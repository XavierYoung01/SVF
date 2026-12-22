#!/bin/bash
#SBATCH --account=pag
#SBATCH --partition=general
#SBATCH --qos=normal
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=24
#SBATCH --mem=48G
#SBATCH --gres=none
#SBATCH --exclusive=user
#SBATCH --time=04:00:00
#SBATCH --output=logs/memokey-ps-%j.log
# Boss #7621 item 2 (PS): the parallel speedup on top of the D-086 input key. Binary ae-$HASH (research/memo-input-key
# merged with trunk c5526630). Paper flags as m4.sbatch's d arms (v21/v22 d flags, AE_D074=0), k from the list.
# Per repeat (REPEATS, default "1 2 3"), per program, per flag F in FLAGS (default "off i011"; i011 = AE_I011=1),
# one run at a time on one node, in an order rotated per repeat:
#   k1 k2 k4 k8   input key on (AE_MEMO_INPUT_KEY=1), AE_PRE_THREADS=n
#   o1 o8         input key off (trunk's call-string key), AE_PRE_THREADS=1, 8
#   s1            key on, one thread, AE_PRE_SPAN=1 (work, span: repeat 1 only; a diagnostic, not a timing)
#   g1            key on, one thread, AE_PRE_DUG=1 (time per outermost loop and dependence SCC: repeat 1 only)
# Every ledger is compared by key (kind, id, site, outcome) with k1 of the same flag and repeat, and k1 with repeat 1's.
# Usage: sbatch --chdir=<m3-harness dir> --export=ALL,HASH=<hash>[,REPEATS=..][,FLAGS=..] memokey-ps.sbatch <list> <run>
set -u
list=$1; run=$PWD/runs/$2; reps=${REPEATS:-"1 2 3"}; first=${reps%% *}; flags=(${FLAGS:-off i011})
bin=$PWD/ae-${HASH:?HASH unset}; [ -x "$bin" ] || { echo "no binary $bin"; exit 2; }
P=/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207; extapi=$P/pre-inputs/extapi.bc
mkdir -p "$run"; cp "$list" "$run/LIST"; cp "$0" "$run/SCRIPT" 2>/dev/null
{ hostname; nproc; lscpu | grep -E "Model name|^CPU\(s\)|Socket|Thread|L3|MHz"; free -g | head -2
  grep Cpus_allowed_list /proc/self/status; } > "$run/HOST" 2>&1
declare -A path kk; names=()
while read -r n p k; do [ -z "$n" ] || [ "${n:0:1}" = "#" ] && continue; names+=("$n"); path[$n]=$p; kk[$n]=${k:-inf}; done < "$list"
sha256sum "$bin" "$extapi" "${path[@]}" > "$run/SHA256"
common=(-ae-sparsity=sparse -stat=false "-extapi=$extapi" -ae-reach-error-queries -overflow=true -null-deref=true
        -ae-libc-values -ae-hosted-argv -ae-getopt-bounds -ae-strlen-bound -ae-summary-cache=false -ae-loop-address-growth=2
        -ae-sparse-routes -ae-component-memo-skip-shared-calls=false -ae-component-memo-skip-internal-calls=false
        -ae-component-memo-call-rule=false -field-limit=0 -widen-delay=1 -ae-string-model=coarse -ae-context-post=false
        -ae-recursive-top=on -ae-dep-order -ae-walk-markers=false)
base_env=(AE_ACT_EMPTY=1 AE_ENTRY_CALLER=1 AE_OVL=1 AE_OVL_STRICT=1 AE_MEMO_RET_PHASE=0 AE_D074=0)
echo "env ${base_env[*]} [AE_I011=1] [AE_MEMO_INPUT_KEY=1] AE_PRE_THREADS=n $bin ${common[*]} [-ae-context-depth=k]; reps=$reps flags=${flags[*]} names=${names[*]}" > "$run/ARM"
one() { # one <name> <rep> <flag> <arm>
  local name=$1 rep=$2 f=$3 a=$4 out=$run/$1.r$2.$3.$4 envs=("${base_env[@]}")
  [ "$f" = i011 ] && envs+=(AE_I011=1)
  case $a in k*|s*|g*) envs+=(AE_MEMO_INPUT_KEY=1) ;; esac
  case $a in s*) envs+=(AE_PRE_SPAN=1) ;; g*) envs+=(AE_PRE_DUG=1) ;; esac
  envs+=("AE_PRE_THREADS=${a:1}")
  local kf=(); [ "${kk[$name]}" != inf ] && kf=("-ae-context-depth=${kk[$name]}")
  local jobs; jobs=$(squeue -h -w "$(hostname -s)" -o '%u:%i:%C' | tr '\n' ' ')
  rm -f "$out.tsv"
  echo "$(date +%T) $name r$rep $f $a load=$(cut -d' ' -f1-3 /proc/loadavg) $jobs" >> "$run/cotenants.txt"
  env "${envs[@]}" /usr/bin/time -f "real=%e user=%U sys=%S maxrss_kb=%M" -o "$out.time" \
    timeout -k 30 3600 "$bin" "${common[@]}" ${kf[@]+"${kf[@]}"} -ae-query-ledger="$out.tsv" "${path[$name]}" > "$out.out" 2> "$out.err"
  echo "rc=$?" > "$out.rc"
}
key() { awk -F'\t' 'NR>1{print $3"\t"$5"\t"$6"\t"$4}' "$1" | sort; }
compare() { [ -s "$1" ] && [ -s "$2" ] || { echo missing; return; }
  local n; n=$(diff <(key "$1") <(key "$2") | grep -c '^[<>]'); [ "$n" = 0 ] && echo equal || echo "DIFFER($n)"; }
arms=(k1 k2 k4 k8 o1 o8)
for rep in $reps; do
  s=$(( (rep - 1) * 2 % ${#arms[@]} )); order=("${arms[@]:$s}" "${arms[@]:0:$s}")
  for name in "${names[@]}"; do for f in "${flags[@]}"; do
    for a in "${order[@]}"; do one "$name" "$rep" "$f" "$a"; done
    [ "$rep" = "$first" ] && { one "$name" "$rep" "$f" s1; one "$name" "$rep" "$f" g1; }
    for a in "${arms[@]}" $([ "$rep" = "$first" ] && echo s1 g1); do out=$run/$name.r$rep.$f.$a
      ph=$(grep -o 'phase_s=[0-9.]*' "$out.err" | head -1); st=$(grep -o 'AE_EXACT_MEMO hits=[0-9]* misses=[0-9]*' "$out.err" | head -1)
      nv=$(grep -o 'node_visits=[0-9]*' "$out.err" | head -1)
      echo "$name r$rep $f $a $(cat "$out.rc") $(tail -1 "$out.time") $ph ${st#AE_EXACT_MEMO } $nv vs-k1=$(compare "$run/$name.r$rep.$f.k1.tsv" "$out.tsv")" >> "$run/summary.txt"
    done
    [ "$rep" != "$first" ] && echo "$name r$rep $f k1 vs-r$first=$(compare "$run/$name.r$first.$f.k1.tsv" "$run/$name.r$rep.$f.k1.tsv")" >> "$run/summary.txt"
  done; done
done
echo done
