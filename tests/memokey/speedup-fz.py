#!/usr/bin/env python3
"""D-095 frozen engine (ae-c4087d90, AE_WPO_A=1 in every arm): speedup table from memokey-fz-ps runs.
Usage: speedup-fz.py <run dir> [<fzc run dir>]
Phase time = phase_s, minimum over repeats; real = wall time of the whole run, minimum over repeats.
T1 = rfb1 (the frozen configuration at one thread). The curve uses fb2/fb4/fb8 (the same configuration without the
routes thread, which acts only before the phase) and rfb8. Old-key column = o1 / rfb8 (o1: the five optimisation
flags off, A on). Visits: fb8 / rfb1 (min and max over repeats). With a fzc run: dep vs ICFG (arms *c*)."""
import re, sys

def load(run):
    rows, bad = {}, []
    for line in open(f"{run}/summary.txt"):
        f = line.split()
        if len(f) < 5 or "rc=" not in line:
            continue
        kv = dict(x.split("=", 1) for x in f[4:] if "=" in x)
        if kv.get("rc") != "0" or kv.get("vs-k1", "equal") != "equal":
            bad.append(line.strip())
        rows.setdefault((f[0], f[3]), []).append(kv)
    return rows, bad

def mn(rows, p, a, k="phase_s"):
    v = [float(kv[k]) for kv in rows.get((p, a), []) if k in kv]
    return min(v) if v else None

run = sys.argv[1]
rows, bad = load(run)
progs = sorted({p for p, a in rows})
print(f"run {run}: {sum(len(v) for v in rows.values())} runs, {len(bad)} not rc=0/equal")
for b in bad[:10]: print("  BAD", b)
print("| program | T1 phase s | T1/T2 | T1/T4 | T1/T8 | T1/T8 (+routes thread) | old-key T1 / T8 | visits T8/T1 | real T1 → T8 s |")
print("|---|---|---|---|---|---|---|---|---|")
for p in progs:
    t1 = mn(rows, p, "rfb1")
    sp = lambda a: f"{t1 / mn(rows, p, a):.2f}" if t1 and mn(rows, p, a) else "–"
    o1 = mn(rows, p, "o1"); r8 = mn(rows, p, "rfb8")
    v1 = [int(kv["node_visits"]) for kv in rows.get((p, "rfb1"), [])]
    v8 = [int(kv["node_visits"]) for kv in rows.get((p, "fb8"), [])]
    vis = f"{min(v8)/min(v1):.2f}–{max(v8)/min(v1):.2f}" if v1 and v8 else "–"
    print(f"| {p} | {t1:.3f} | {sp('fb2')} | {sp('fb4')} | {sp('fb8')} | {sp('rfb8')} | {o1 / r8:.2f} | {vis} | "
          f"{mn(rows, p, 'rfb1', 'real'):.2f} → {mn(rows, p, 'rfb8', 'real'):.2f} |")
if len(sys.argv) > 2:
    crow, cbad = load(sys.argv[2])
    print(f"\nICFG run {sys.argv[2]}: {sum(len(v) for v in crow.values())} runs, {len(cbad)} not rc=0/equal")
    print("| program | dep T1 s | ICFG T1 s | dep/ICFG T1 | dep T8 s | ICFG T8 s | dep/ICFG T8 | ICFG T1/T8 | dep/ICFG real T1 | dep/ICFG real T8 |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    for p in sorted({p for p, a in crow}):
        d1, c1, d8, c8 = (mn(crow, p, a) for a in ("rfb1", "rfbc1", "rfb8", "rfbc8"))
        r = lambda a, b: mn(crow, p, a, "real") / mn(crow, p, b, "real")
        print(f"| {p} | {d1:.3f} | {c1:.3f} | {d1/c1:.2f} | {d8:.3f} | {c8:.3f} | {d8/c8:.2f} | {c1/c8:.2f} | "
              f"{r('rfb1','rfbc1'):.2f} | {r('rfb8','rfbc8'):.2f} |")
