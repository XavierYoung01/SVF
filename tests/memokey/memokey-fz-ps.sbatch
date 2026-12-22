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
#SBATCH --output=logs/memokey-fz-ps-%j.log
# Boss #7780 (PS): memokey-fz-ps = memokey-fr-ps plus BASE_EXTRA (words added to every arm's environment; the frozen
# binary runs with BASE_EXTRA=AE_WPO_A=1, option A) on ae-c4087d90 = 3bdb8488 + A.
# *c* (D-095 dep vs ICFG): the same arm without -ae-dep-order, i.e. the engine's ICFG-WTO order.
# Earlier header (memokey-fr-ps): Boss #7769 (PS): memokey-fr-ps = memokey-lp-ps plus *f* = AE_FACET_REUSE=1 (Nolan 1cc8e227), one binary ae-3bdb8488.
# Earlier header (memokey-fl-ps): Boss #7644 item 4 (PS): the parallel speedup with the in-flight memo wait (AE_MEMO_INFLIGHT=1) on top of the D-086
# input key. Binary ae-$HASH (research/memo-input-key 1eeec782, trunk c5526630 merged). Derived from memokey-ps.sbatch
# (Boss #7621 run); paper flags as m4.sbatch's d arms (v21/v22 d flags, AE_D074=0), k from the list.
# Per repeat (REPEATS, default "1 2 3"), per program, per flag F in FLAGS (default "off i011"; i011 = AE_I011=1),
# one run at a time on one node, in an order rotated per repeat:
#   k1 k2 k4 k8   input key on and the in-flight wait on (AE_MEMO_INPUT_KEY=1 AE_MEMO_INFLIGHT=1), AE_PRE_THREADS=n
#   n8            input key on, wait off, 8 threads (this morning's k8)
#   o1            input key off (trunk's call-string key), one thread (this morning's engine)
#   s1            key on, one thread, AE_PRE_SPAN=1 AE_PRE_LOOPSPAN=1 (Boss #7670; repeat 1 only, a diagnostic)
#   i1 i2 i8      as kN plus AE_PRE_IDLE=1 (Boss #7697 item 3: where threads sleep; print-only)
#   xN pN bN      as kN plus AE_PRE_INDIRECT=1 (x), AE_PRE_SPARE=1 (p), or both (b) (Boss #7697 items 1 and 2)
#   xiN piN biN   the same plus AE_PRE_IDLE=1 (probe columns)
# An arm is <letters><threads>.
# ARMS (default "k1 k2 k4 k8 n8 o1") are rotated per repeat; EXTRA (default "s1") runs once, in the first repeat.
# Every ledger is compared by key (kind, id, site, outcome) with k1 of the same flag and repeat, and k1 with repeat 1's.
# Usage: sbatch --chdir=<m3-harness dir> --export=ALL,HASH=<hash>[,REPEATS=..][,FLAGS=..] memokey-ps.sbatch <list> <run>
set -u
list=$1; run=$PWD/runs/$2; reps=${REPEATS:-"1 2 3"}; first=${reps%% *}; flags=(${FLAGS:-off i011})
bin=$PWD/${BINPREFIX:-ae}-${HASH:?HASH unset}; [ -x "$bin" ] || { echo "no binary $bin"; exit 2; } # BINPREFIX=ae-tsan: the TSan build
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
base_env+=(${BASE_EXTRA:-})
echo "env ${base_env[*]} [AE_I011=1] [AE_MEMO_INPUT_KEY=1 [AE_MEMO_INFLIGHT=1]] AE_PRE_THREADS=n $bin ${common[*]} [-ae-context-depth=k]; reps=$reps flags=${flags[*]} names=${names[*]}" > "$run/ARM"
one() { # one <name> <rep> <flag> <arm>
  local name=$1 rep=$2 f=$3 a=$4 out=$run/$1.r$2.$3.$4 envs=("${base_env[@]}")
  [ "$f" = i011 ] && envs+=(AE_I011=1)
  local tag=${a%%[0-9]*} th=${a##*[!0-9]}
  case $tag in o) ;; *) envs+=(AE_MEMO_INPUT_KEY=1) ;; esac
  case $tag in n|o|s) ;; *) envs+=(AE_MEMO_INFLIGHT=1) ;; esac
  case $tag in s) envs+=(AE_PRE_SPAN=1 AE_PRE_LOOPSPAN=1) ;; esac
  case $tag in i|*i) envs+=(AE_PRE_IDLE=1) ;; esac
  case $tag in *x*|*b*) envs+=(AE_PRE_INDIRECT=1) ;; esac
  case $tag in *p*|*b*) envs+=(AE_PRE_SPARE=1) ;; esac
  case $tag in r*) envs+=(AE_ROUTES_META_THREAD=1) ;; esac
  case $tag in *l*) envs+=(AE_PRE_LOCKPROF=1) ;; esac
  case $tag in *f*) envs+=(AE_FACET_REUSE=1) ;; esac
  envs+=("AE_PRE_THREADS=$th")
  local cm=("${common[@]}"); case $tag in *c*) cm=(); for w in "${common[@]}"; do [ "$w" = -ae-dep-order ] || cm+=("$w"); done ;; esac
  local kf=(); [ "${kk[$name]}" != inf ] && kf=("-ae-context-depth=${kk[$name]}")
  local jobs; jobs=$(squeue -h -w "$(hostname -s)" -o '%u:%i:%C' | tr '\n' ' ')
  rm -f "$out.tsv"
  echo "$(date +%T) $name r$rep $f $a load=$(cut -d' ' -f1-3 /proc/loadavg) $jobs" >> "$run/cotenants.txt"
  env "${envs[@]}" /usr/bin/time -f "real=%e user=%U sys=%S maxrss_kb=%M" -o "$out.time" \
    timeout -k 30 3600 "$bin" "${cm[@]}" ${kf[@]+"${kf[@]}"} -ae-query-ledger="$out.tsv" "${path[$name]}" > "$out.out" 2> "$out.err"
  echo "rc=$?" > "$out.rc"
}
key() { awk -F'\t' 'NR>1{print $3"\t"$5"\t"$6"\t"$4}' "$1" | sort; }
compare() { [ -s "$1" ] && [ -s "$2" ] || { echo missing; return; }
  local n; n=$(diff <(key "$1") <(key "$2") | grep -c '^[<>]'); [ "$n" = 0 ] && echo equal || echo "DIFFER($n)"; }
arms=(${ARMS:-k1 k2 k4 k8 n8 o1}); extra=(${EXTRA-s1})
for rep in $reps; do
  s=$(( (rep - 1) * 2 % ${#arms[@]} )); order=("${arms[@]:$s}" "${arms[@]:0:$s}")
  for name in "${names[@]}"; do for f in "${flags[@]}"; do
    for a in "${order[@]}"; do one "$name" "$rep" "$f" "$a"; done
    [ "$rep" = "$first" ] && for a in ${extra[@]+"${extra[@]}"}; do one "$name" "$rep" "$f" "$a"; done
    for a in "${arms[@]}" $([ "$rep" = "$first" ] && echo ${extra[@]+"${extra[@]}"}); do out=$run/$name.r$rep.$f.$a
      ph=$(grep -o 'phase_s=[0-9.]*' "$out.err" | head -1); st=$(grep -o 'AE_EXACT_MEMO hits=[0-9]* misses=[0-9]*' "$out.err" | head -1)
      nv=$(grep -o 'node_visits=[0-9]*' "$out.err" | head -1)
      fl=$(grep -o 'waits=[0-9]* wait_hits=[0-9]* wait_no_entry=[0-9]* helped_tasks=[0-9]* idle_waits=[0-9]*' "$out.err" | head -1)
      fl="$fl $(grep -o 'slept_s=[0-9.]* waited_s=[0-9.]*' "$out.err" | head -1)"
      fl="$fl $(grep -o 'own_wait_slept_s=[0-9.]* own_wait_slept_others_ready_s=[0-9.]* own_wait_sleeps=[0-9]* own_wait_slept_others_queued_s=[0-9.]* worker_idle_s=[0-9.]*' "$out.err" | head -1)"
      fl="$fl $(grep -o 'peak_threads=[0-9]* peak_running=[0-9]* running_avg=[0-9.]* pool_wall_s=[0-9.]* spares=[0-9]* parks=[0-9]* slot_waits=[0-9]* slot_wait_s=[0-9.]*' "$out.err" | head -1)"
      fl="$fl $(grep -o 'AE_PRE_INDIRECT_RUNS calls=[0-9]*' "$out.err" | head -1 | sed 's/AE_PRE_INDIRECT_RUNS calls/indirect_calls/')"
      fl="$fl $(grep -o 'queue_blocked=[0-9]* queue_blocked_s=[0-9.]* memo_blocked=[0-9]* memo_blocked_s=[0-9.]* spawn_s=[0-9.]*' "$out.err" | head -1)"
      fl="$fl $(grep -o ' routes_s=[0-9.]*' "$out.err" | head -1) $(grep -o 'prefill_s=[0-9.]* meta_s=[0-9.]* join_wait_s=[0-9.]*' "$out.err" | head -1)"
      fl="$fl $(grep -o "AE_FACET_REUSE hits=[0-9]* misses=[0-9]*" "$out.err" | head -1 | sed s/AE_FACET_REUSE/facet/)"
      echo "$name r$rep $f $a $(cat "$out.rc") $(tail -1 "$out.time") $ph ${st#AE_EXACT_MEMO } $nv $fl vs-k1=$(compare "$run/$name.r$rep.$f.k1.tsv" "$out.tsv")" >> "$run/summary.txt"
    done
    [ "$rep" != "$first" ] && echo "$name r$rep $f k1 vs-r$first=$(compare "$run/$name.r$first.$f.k1.tsv" "$run/$name.r$rep.$f.k1.tsv")" >> "$run/summary.txt"
  done; done
done
echo done
