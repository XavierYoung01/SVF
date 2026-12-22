#!/usr/bin/env python3
"""D-086 (Boss #7598): per program and flag, compare the key-off, key-on and exact-memo-off ledgers and print
visits, hits, misses, cross hits, stored inputs, max RSS and wall time. Usage: compare.py <bigdir>"""
import os, re, sys
D = sys.argv[1]
RANK = {"Safe": 1, "Unknown": 2, "May": 3}
def ledger(path):
    rows = {}
    for line in open(path).read().splitlines()[1:]:
        f = line.split("\t")
        rows[(f[4], f[2])] = f[3]  # stable identity, kind -> outcome
    return rows
def stats(path):
    text = open(path).read()
    out = {}
    m = re.search(r"AE_EXACT_MEMO hits=(\d+) misses=(\d+).*?node_visits=(\d+)", text)
    if m:
        out.update(hits=int(m[1]), misses=int(m[2]), visits=int(m[3]))
    m = re.search(r"AE_MEMO_INPUT_KEY depth_in_key=(\d) keys=(\d+) inputs=(\d+) widest=(\d+) cross_hits=(\d+)", text)
    if m:
        out.update(depth=int(m[1]), keys=int(m[2]), inputs=int(m[3]), widest=int(m[4]), cross=int(m[5]))
    m = re.search(r"Block_Trace\D*(\d+)", text)
    m = re.search(r"(\d+)\s+maximum resident set size", text)
    if m:
        out["rss_mb"] = int(m[1]) // (1 << 20)
    m = re.search(r"([\d.]+) real", text)
    if m:
        out["real"] = float(m[1])
    return out
print("| program | flag | ledger on = off | rows | rows stronger than exact-memo-off | visits off → on | hits off → on (cross) | misses off → on | inputs (widest) | RSS MB off/on | wall s off/on |")
print("|---|---|---|---|---|---|---|---|---|---|---|")
for prog in ["e2ps", "panel", "barcode", "udlfb", "e2fsck"]:
    for flag in ["off", "i011"]:
        base = f"{D}/{prog}.{flag}"
        if not (os.path.exists(f"{base}.off.tsv") and os.path.exists(f"{base}.on.tsv")):
            continue
        off, on = ledger(f"{base}.off.tsv"), ledger(f"{base}.on.tsv")
        same = open(f"{base}.off.tsv").read() == open(f"{base}.on.tsv").read()
        so, sn = stats(f"{base}.off.err"), stats(f"{base}.on.err")
        stronger, memooff_v = "-", "-"
        if f"{base}.memooff done rc=0" in open(f"{D}/driver.log").read():
            mo = ledger(f"{base}.memooff.tsv")
            ids = set(mo) ^ set(on)
            bad = [k for k in on if k in mo and RANK[on[k]] < RANK[mo[k]]]
            stronger = f"{len(bad)} (ids differ: {len(ids)})"
            memooff_v = str(stats(f"{base}.memooff.err").get("visits", "?"))
        print(f"| {prog} | {flag} | {'yes' if same else 'NO'} | {len(on)} | {stronger} | "
              f"{so.get("visits")} → {sn.get("visits")} ({100*(1-sn.get("visits",0)/so.get("visits",1)):.1f}% fewer) | {so.get('hits')} → {sn.get('hits')} ({sn.get('cross')}) | "
              f"{so.get('misses')} → {sn.get('misses')} | {sn.get('inputs')} ({sn.get('widest')}) | "
              f"{so.get('rss_mb')}/{sn.get('rss_mb')} | {so.get('real')}/{sn.get('real')} |")
