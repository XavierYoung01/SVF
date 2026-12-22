#!/usr/bin/env python3
"""Nolan, Boss #7720: AE_FACET_REUSE timing (CSE runs facet-small, facet-e2fsck) -> page/data/facet.json and a
markdown table on stdout. Arms: i = ICFG-WTO baseline, b = dep-order baseline (403689ac), f = dep-order with
AE_FACET_REUSE=1 (1cc8e227), x = fix binary flag off; 1/8 threads. Minimum phase over repeats per arm."""
import json, re, sys
from pathlib import Path

H = Path(__file__).resolve().parent
CSE = H / "cse"
PAGE = H.parent / "dvi2" / "page" / "data" / "facet.json"
NAMES = {"e2ps-4.34": "e2ps", "barcode-0.96": "barcode", "udlfb": "udlfb", "panel": "panel",
         "OSS__e2fsprogs-1.45.0__e2fsck.bc": "e2fsck"}
ORDER = ["e2ps", "barcode", "udlfb", "panel", "e2fsck"]
# Mac profile (ae-dvi2-facetprof, dep T1, AE_FACET_PROF=1): steps, bases, same_as_before/had_before, freed edges.
PROF = {}
for f in (H / "prof").glob("p.*.err"):
    m = re.search(r"AE_FACET_PROF (.*)", f.read_text(errors="replace"))
    if m:
        PROF[f.name.split(".")[1]] = {k: float(v) for k, v in (kv.split("=") for kv in m.group(1).split())}

line = re.compile(r"^(\S+) r(\d+) (\w+) rc=(\d+) real=([\d.]+) user=([\d.]+) sys=([\d.]+) maxrss_kb=(\d+) "
                  r"setup_s=([\d.]+) phase_s=([\d.]+)(.*?) vs-b1=(\S+)")
runs, ledger_ok, rcs = {}, {}, []
for s in sorted(CSE.glob("*/summary.txt")):
    for l in s.read_text().splitlines():
        m = line.match(l)
        if m:
            n = NAMES.get(m.group(1), m.group(1)); arm = m.group(3)
            if m.group(4) != "0":
                rcs.append(l)
            r = runs.setdefault(n, {}).setdefault(arm, [])
            reuse = re.search(r"AE_FACET_REUSE,(\S+)", m.group(11))
            rd = dict(kv.split("=") for kv in reuse.group(1).split(",")) if reuse else {}
            r.append({"rep": int(m.group(2)), "phase": float(m.group(10)), "setup": float(m.group(9)),
                      "real": float(m.group(5)), "rss_mb": int(m.group(8)) / 1024, "reuse": {k: int(v) for k, v in rd.items()}})
            ledger_ok.setdefault(n, True)
            if m.group(12) != "equal":
                ledger_ok[n] = False
        elif " vs-r" in l:
            n = NAMES.get(l.split()[0], l.split()[0])
            if not l.rstrip().endswith("=equal"):
                ledger_ok[n] = False

out = []
for n in ORDER + sorted(set(runs) - set(ORDER)):
    if n not in runs:
        continue
    t = {}
    for arm, rs in runs[n].items():
        best = min(rs, key=lambda r: r["phase"])
        t[arm] = {"phase_s": best["phase"], "setup_s": best["setup"], "real_s": best["real"],
                  "rss_mb": max(r["rss_mb"] for r in rs), "all": [round(r["phase"], 3) for r in sorted(rs, key=lambda r: r["rep"])],
                  "reuse": best["reuse"]}
    p = PROF.get(n, {})
    prof = {}
    if p:
        prof = {"steps": p["loops"], "facet_s": p["loop_s"], "bases_per_step": p["bases"] / max(p["loops"], 1),
                "same_frac": p["same_as_before"] / max(p["had_before"], 1), "freed_edges": p["anyfreed_edges"],
                "release_calls": p["release_calls"], "release_effective": p["release_effective"]}
    out.append({"id": n, "timing": t, "ledger_same": ledger_ok.get(n, False), "prof": prof})

PAGE.write_text(json.dumps(out, ensure_ascii=False, indent=1))
g = lambda e, a, k="phase_s": e["timing"].get(a, {}).get(k)
r = lambda a, b: f"{a / b:.2f}" if a and b else "–"
print("| program | dep T1 before | dep T1 fix | fix÷before T1 | dep T8 before | dep T8 fix | fix÷before T8 | dep÷ICFG T1 before→fix | dep÷ICFG T8 before→fix | total dep÷ICFG T1 before→fix | hits | flag off ÷ before | ledgers |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for e in out:
    ru = e["timing"].get("f1", {}).get("reuse", {})
    tot = sum(ru.get(k, 0) for k in ("hits", "misses", "freed_hits", "freed_misses"))
    hit = (ru.get("hits", 0) + ru.get("freed_hits", 0)) / tot if tot else None
    print(f"| {e['id']} | {g(e,'b1') or 0:.3f} | {g(e,'f1') or 0:.3f} | {r(g(e,'f1'), g(e,'b1'))} | {g(e,'b8') or 0:.3f} | {g(e,'f8') or 0:.3f} | "
          f"{r(g(e,'f8'), g(e,'b8'))} | {r(g(e,'b1'), g(e,'i1'))} → {r(g(e,'f1'), g(e,'i1'))} | {r(g(e,'b8'), g(e,'i8'))} → {r(g(e,'f8'), g(e,'i8'))} | "
          f"{r(g(e,'b1','real_s'), g(e,'i1','real_s'))} → {r(g(e,'f1','real_s'), g(e,'i1','real_s'))} | "
          f"{'–' if hit is None else f'{hit:.0%}'} | {r(g(e,'x1'), g(e,'b1'))} | {'same' if e['ledger_same'] else 'DIFFER'} |")
if rcs:
    print("\nnonzero rc:\n" + "\n".join(rcs), file=sys.stderr)
