#!/bin/bash
# Usage: t113-irmp3-reachability.sh /absolute/path/to/ae /absolute/path/to/extapi.bc
set -euo pipefail
binary=$1
extapi=$2
directory=$(cd "$(dirname "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
gzip -dc "$directory/t113-irmp3.ll.gz" > "$scratch/irmp3.ll"
"$binary" -ae-sparsity=sparse -stat=false "-extapi=$extapi" -overflow -null-deref \
    "$scratch/irmp3.ll" > "$scratch/output.log" 2>&1
python3 - "$scratch/output.log" <<'PY'
from pathlib import Path
import re
import sys

text = re.sub(r'\x1b\[[0-9;]*m', '', Path(sys.argv[1]).read_text(errors='replace'))
alarms = [line for line in text.splitlines() if 'FullNullPtrDereference' in line
          and 'display.c' in line]
for line in (43, 81):
    if not any(f'"ln": {line},' in alarm for alarm in alarms):
        raise SystemExit(f'missing reachable fmt==NULL alarm at display.c:{line}')
print('irmp3 fmt==NULL paths reached; display.c:43 and :81 alarm')
PY
