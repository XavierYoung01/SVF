#!/usr/bin/env python3
"""Boss #7621 items 1-2: speedup table from memokey-ps.sbatch runs (cse/<run>/summary.txt + ps-ae-<run>.txt).

Per program and flag: minimum over repeats of phase_s (and real) for k1 k2 k4 k8 (input key on) and o1 o8 (key off);
T1/Tn = min k1 / min kn; visits, hits and misses per arm (repeat 1, and their range over repeats); ledger check
(every arm equal to k1, k1 equal across repeats); s1 (AE_PRE_SPAN) and g1 (AE_PRE_DUG) lines.
Usage: speedup.py <cse run dir> [...]   prints Markdown."""
import re, sys, collections

def parse(run):
    rows = collections.defaultdict(list)  # (name, flag, arm) -> [dict]
    ledger_bad = []
    for line in open(f"{run}/summary.txt"):
        f = line.split()
        if len(f) >= 5 and f[4].startswith("vs-r"):
            if not f[4].endswith("=equal"):
                ledger_bad.append(line.strip())
            continue
        name, rep, flag, arm = f[0], f[1], f[2], f[3]
        d = dict(kv.split("=", 1) for kv in f[4:] if "=" in kv)
        d["rep"] = rep
        rows[(name, flag, arm)].append(d)
        if d.get("vs-k1") != "equal" or d.get("rc") != "0":
            ledger_bad.append(line.strip())
    return rows, ledger_bad

def diag(run):
    out = collections.defaultdict(list)  # (name, flag, arm) -> AE lines
    cur = None
    name = run.rstrip("/").split("/")[-1]
    for line in open(f"{run}/ps-ae-{name}.txt"):
        if line.startswith("== "):
            stem = line.split()[1]  # name.rN.flag.arm
            parts = stem.split(".")
            cur = (".".join(parts[:-3]), parts[-2], parts[-1], parts[-3])
            continue
        if cur and cur[3] == "r1" and cur[2] in ("s1", "g1"):
            out[cur[:3]].append(line.rstrip())
    return out

def main():
    arms = ["k1", "k2", "k4", "k8", "o1", "o8"]
    for run in sys.argv[1:]:
        rows, bad = parse(run)
        dg = diag(run)
        names = []
        for (n, fl, a) in rows:
            if n not in names:
                names.append(n)
        print(f"## {run.split('/')[-1]}\n")
        print(f"ledger problems: {len(bad)}" + ("".join("\n  " + b for b in bad[:10])))
        print()
        print("| program | flag | reps | phase s k1 / k2 / k4 / k8 (min) | T1/T2 | T1/T4 | T1/T8 | key off o1 / o8 | off T1/T8 | o1/k1 |")
        print("|---|---|---|---|---|---|---|---|---|---|")
        for n in names:
            for fl in ("off", "i011"):
                if (n, fl, "k1") not in rows:
                    continue
                m = {a: min(float(d["phase_s"]) for d in rows[(n, fl, a)]) for a in arms}
                reps = len(rows[(n, fl, "k1")])
                print(f"| {n} | {fl} | {reps} | {m['k1']:.2f} / {m['k2']:.2f} / {m['k4']:.2f} / {m['k8']:.2f} | "
                      f"{m['k1']/m['k2']:.2f} | {m['k1']/m['k4']:.2f} | {m['k1']/m['k8']:.2f} | {m['o1']:.2f} / {m['o8']:.2f} | "
                      f"{m['o1']/m['o8']:.2f} | {m['o1']/m['k1']:.2f} |")
        print()
        print("| program | flag | arm | visits (r1; min–max) | hits | misses | real s (min) |")
        print("|---|---|---|---|---|---|---|")
        for n in names:
            for fl in ("off", "i011"):
                for a in arms:
                    ds = rows.get((n, fl, a))
                    if not ds:
                        continue
                    v = [int(d["node_visits"]) for d in ds if "node_visits" in d]
                    r1 = ds[0]
                    print(f"| {n} | {fl} | {a} | {r1.get('node_visits','-')} ({min(v) if v else '-'}–{max(v) if v else '-'}) | "
                          f"{r1.get('hits','-')} | {r1.get('misses','-')} | {min(float(d['real']) for d in ds):.2f} |")
        print()
        for n in names:
            for fl in ("off", "i011"):
                for a in ("s1", "g1"):
                    ls = dg.get((n, fl, a), [])
                    keep = [l for l in ls if l.startswith(("AE_PRE_SPAN ", "AE_PHASE", "AE_PRE_DUG split", "AE_PRE_DUG time_all"))]
                    loops = [l for l in ls if l.startswith("AE_PRE_DUG loop")][:6]
                    if keep or loops:
                        print(f"### {n} {fl} {a}")
                        print("```")
                        print("\n".join(keep + loops))
                        print("```")

main()
