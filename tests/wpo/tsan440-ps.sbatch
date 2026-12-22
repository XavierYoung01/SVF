#!/bin/bash
#SBATCH --account=pag
#SBATCH --partition=general
#SBATCH --qos=normal
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=16
#SBATCH --mem=96G
#SBATCH --gres=none
#SBATCH --time=04:00:00
#SBATCH --output=logs/tsan440-ps-%j.log
# Boss #7895 item 2 (TSan gate): tsan424-ps.sbatch on the ThreadSanitizer build of 440013b9 (build.sbatch 440013b9 tsan,
# GCC 14) at T8 under the paper flags: the 139 tiny cases (bc shared with runs/tsan424-ps/bc), then the four small
# programs and e2fsck (k=4), one run at a time. Correctness only. Program ledgers are compared by key with release
# 424d46f3 rfb8 repeat 1 (runs/memokey-fs2-ps-{b,a}). Exit 1 if any TSan warning or any rc other than 0.
# Usage: sbatch --chdir=/mnt/scratch/PAG/yjw/projects/m3-harness-20261210 m4/tsan440-ps.sbatch
set -u
source m4/common424-ps.inc
bin=$H/ae-tsan-440013b9; run=$H/runs/tsan440-ps; bcs=$H/runs/tsan424-ps/bc; mkdir -p "$run/out"
sha256sum "$bin" > "$run/SHA256"; hostname > "$run/HOST"
ldd "$bin" | grep -i tsan > "$run/LDD-TSAN" || echo "NO libtsan linked" > "$run/LDD-TSAN"
ulimit -s 65520
fail=0
tsan() { local out=$1; shift; TSAN_OPTIONS="halt_on_error=0 report_signal_unsafe=0 history_size=4 log_path=$out.tsan" one "$bin" "$out" "$@"; }
for bc in "$bcs"/*.bc; do c=$(basename "$bc" .bc); LIMIT=600 tsan "$run/out/$c" "$bc" inf 8
  w=$(cat "$run/out/$c".tsan.* "$run/out/$c.err" 2>/dev/null | grep -c 'WARNING: ThreadSanitizer')
  grep -q '^rc=0$' "$run/out/$c.rc" || fail=1
  echo "$c $(cat "$run/out/$c.rc") $(cat "$run/out/$c.time") tsan_warnings=$w" >> "$run/tiny-summary.txt"; done
for l in "${progs[@]}"; do read -r n p k <<< "$l"; tsan "$run/out/$n" "$p" "$k" 8
  w=$(cat "$run/out/$n".tsan.* "$run/out/$n.err" 2>/dev/null | grep -c 'WARNING: ThreadSanitizer')
  grep -q '^rc=0$' "$run/out/$n.rc" || fail=1
  ref=$(ls $H/runs/memokey-fs2-ps-?/$n.r1.off.rfb8.tsv | head -1)
  d=$(diff <(key "$ref") <(key "$run/out/$n.tsv") | grep -c '^[<>]'); [ "$d" = 0 ] || fail=1
  echo "$n $(cat "$run/out/$n.rc") $(cat "$run/out/$n.time") tsan_warnings=$w vs-release-424-rfb8-r1-key-diff=$d $(grep -o 'peak_threads=[0-9]* peak_running=[0-9]*' "$run/out/$n.err" | head -1)" >> "$run/summary.txt"; done
total=$(cat "$run"/out/*.tsan.* 2>/dev/null | grep -c 'WARNING: ThreadSanitizer'); [ "$total" = 0 ] || fail=1
echo "total tsan warnings: $total (log files: $(ls "$run"/out/*.tsan.* 2>/dev/null | wc -l))" >> "$run/summary.txt"
echo "gate: $([ $fail = 0 ] && echo PASS || echo FAIL)" >> "$run/summary.txt"
echo done; exit $fail
