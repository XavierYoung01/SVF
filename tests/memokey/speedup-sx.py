#!/usr/bin/env python3
"""Boss #7697 items 1, 2 and 4: speedup tables from a memokey-fl-ps.sbatch run with arms kN (key + wait), xN (+ indirect
targets as tasks), pN (+ spare workers), bN (both), o1 (old key) and probe arms (i, xi, pi, bi with AE_PRE_IDLE).
Usage: speedup-sx.py <run dir with summary.txt and cotenants.txt>

Times are phase_s, minimum over repeats. T1 is k1 (the headline is relative to it); old-key T1 / Tn uses o1.
Probe columns, from one repeat: threads parked on average in own-DAG waits (own_wait_slept_s / phase_s) and in
in-flight waits (slept_s / phase_s), running threads on average (running_avg), peak threads and peak running."""
import collections, re, sys

run = sys.argv[1]
rows = {}
problems = []
for line in open(f"{run}/summary.txt"):
    f = line.split()
    if len(f) < 5 or "rc=" not in line:
        if "vs-r" in line and "equal" not in line:
            problems.append(line.strip())
        continue
    prog, rep, flag, arm = f[0], f[1], f[2], f[3]
    kv = dict(x.split("=", 1) for x in f[4:] if "=" in x)
    if kv.get("rc") != "0" or kv.get("vs-k1") != "equal":
        problems.append(line.strip())
    rows[(prog, rep, flag, arm)] = kv

loads = [float(m[1]) for m in re.finditer(r"load=([\d.]+)", open(f"{run}/cotenants.txt").read())]
others = [l.strip() for l in open(f"{run}/cotenants.txt") if "load=" not in l and l.strip()]


def best(prog, flag, arm, key="phase_s"):
    vals = [float(kv[key]) for (p, r, fl, a), kv in rows.items() if (p, fl, a) == (prog, flag, arm) and key in kv]
    return min(vals) if vals else None


def first(prog, flag, arm):
    for (p, r, fl, a), kv in sorted(rows.items()):
        if (p, fl, a) == (prog, flag, arm):
            return kv
    return None


progs = sorted({p for p, _, _, _ in rows}, key=lambda p: ["udlfb", "barcode-0.96", "e2ps-4.34", "panel"].index(p)
               if p in ["udlfb", "barcode-0.96", "e2ps-4.34", "panel"] else 9)
flags = ["off", "i011"]
reps = sorted({r for _, r, _, _ in rows})
print(f"## {run.rstrip('/').split('/')[-1]}\n")
print(f"{len(rows)} runs, repeats {' '.join(reps)}; ledger or exit problems: {len(problems)}; "
      f"1-min load at run start {min(loads):.2f}-{max(loads):.2f}; co-tenant lines: {len(others)}\n")
for p in problems[:10]:
    print("PROBLEM", p)

print("| program | flag | T1 s | family | T1/T2 | T1/T4 | T1/T8 | old-key T1 / T8 | visits T8/T1 | indirect calls |")
print("|---|---|---|---|---|---|---|---|---|---|")
for prog in progs:
    for flag in flags:
        t1 = best(prog, flag, "k1")
        o1 = best(prog, flag, "o1")
        v1 = best(prog, flag, "k1", "node_visits")
        if t1 is None:
            continue
        for fam, name in [("k", "wait (before)"), ("x", "+ indirect"), ("p", "+ spare"), ("b", "+ both")]:
            cells = []
            for n in (2, 4, 8):
                tn = best(prog, flag, f"{fam}{n}")
                cells.append(f"{t1 / tn:.2f}" if tn else "-")
            t8 = best(prog, flag, f"{fam}8")
            v8 = [float(kv["node_visits"]) for (p, r, fl, a), kv in rows.items()
                  if (p, fl, a) == (prog, flag, f"{fam}8") and "node_visits" in kv]
            calls = first(prog, flag, f"{fam}8") or {}
            print(f"| {prog} | {flag} | {t1:.2f} | {name} | {' | '.join(cells)} | "
                  f"{o1 / t8:.2f} | {min(v8) / v1:.2f}-{max(v8) / v1:.2f} | {calls.get('indirect_calls', '-')} |"
                  if t8 and o1 and v8 else f"| {prog} | {flag} | {t1:.2f} | {name} | {' | '.join(cells)} | - | - | - |")

print("\nProbe arms (repeat 1; threads on average over the phase):\n")
print("| program | flag | arm | phase s | parked own-DAG | parked in-flight | running avg | peak threads | "
      "peak running | spares | slot waits (s) |")
print("|---|---|---|---|---|---|---|---|---|---|---|")
for prog in progs:
    for flag in flags:
        for arm in ["i2", "pi2", "bi2", "i8", "xi8", "pi8", "bi8"]:
            kv = first(prog, flag, arm)
            if not kv:
                continue
            ph = float(kv["phase_s"])
            own = float(kv.get("own_wait_slept_s", 0)) / ph
            inf = float(kv.get("slept_s", 0)) / ph
            print(f"| {prog} | {flag} | {arm} | {ph:.2f} | {own:.2f} | {inf:.2f} | {kv.get('running_avg', '-')} | "
                  f"{kv.get('peak_threads', '-')} | {kv.get('peak_running', '-')} | {kv.get('spares', '-')} | "
                  f"{kv.get('slot_waits', '-')} ({kv.get('slot_wait_s', '-')}) |")

# Item 4 (AE_ROUTES_META_THREAD, arm letter r): route setup and whole-run wall time, minimum over repeats.
if any(a.startswith("r") for _, _, _, a in rows):
    print("\nItem 4, route setup on two threads (minimum over repeats; real = whole run):\n")
    print("| program | flag | routes s k1 -> r1 | real s k1 -> r1 | routes s b8 -> rb8 | real s b8 -> rb8 | "
          "meta s (r1) | join wait s (r1) |")
    print("|---|---|---|---|---|---|---|---|")
    for prog in progs:
        for flag in flags:
            cells = []
            for base, arm in (("k1", "r1"), ("b8", "rb8")):
                for key in ("routes_s", "real"):
                    a, b = best(prog, flag, base, key), best(prog, flag, arm, key)
                    cells.append(f"{a:.2f} -> {b:.2f}" if a and b else "-")
            meta = best(prog, flag, "r1", "meta_s")
            wait = best(prog, flag, "r1", "join_wait_s")
            print(f"| {prog} | {flag} | {' | '.join(cells)} | {meta if meta is not None else '-'} | "
                  f"{wait if wait is not None else '-'} |")
