#!/usr/bin/env python3
"""Summarise tiny-fl.sh runs: per case, flag and arm, the misses and hits seen across runs, the in-flight counters
(summed), crashes, and whether every ledger equals the t1 key-on ledger. Usage: tiny-fl.py <dir> <case> ..."""
import glob, os, re, sys
from collections import Counter
D = sys.argv[1]
def ledger(p):
    return sorted(l.split("\t")[2:5] for l in open(p).read().splitlines()[1:]) if os.path.exists(p) else None
for c in sys.argv[2:]:
    for f in ("off", "i011"):
        ref = ledger(f"{D}/{c}.{f}.t1on.0.tsv")
        print(f"{c} {f}: t1 key-on ledger rows={len(ref) if ref else None}")
        for arm in ("t1on", "t1old", "t1fl", "t8nofl", "t8fl", "t2fl", "t8flold"):
            runs = sorted(glob.glob(f"{D}/{c}.{f}.{arm}.*.err"))
            mh, fl, bad, crash = Counter(), Counter(), 0, 0
            for e in runs:
                t = open(e).read()
                m = re.search(r"AE_EXACT_MEMO hits=(\d+) misses=(\d+)", t)
                mh[(int(m[2]), int(m[1])) if m else None] += 1
                m = re.search(r"AE_MEMO_INFLIGHT (.*)", t)
                if m:
                    for kv in m[1].split():
                        k, v = kv.split("=")
                        fl[k] += int(v)
                if ledger(e[:-4] + ".tsv") != ref:
                    bad += 1
                if not re.search(r"\n\s*[\d.]+ real", t):
                    crash += 1
            mhs = " ".join(f"{k[0]}m/{k[1]}h x{n}" if k else f"none x{n}" for k, n in sorted(mh.items(), key=str))
            fls = " ".join(f"{k}={v}" for k, v in fl.items() if v) if fl else ""
            print(f"  {arm:8s} runs={len(runs):2d} ledger_diff={bad} no_exit={crash}  [{mhs}]  {fls}")
