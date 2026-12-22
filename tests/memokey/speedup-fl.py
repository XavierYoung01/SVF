#!/usr/bin/env python3
"""Boss #7644 item 4: speedup table from memokey-fl-ps.sbatch runs (cse/<run>/summary.txt + cotenants.txt).

Per program and flag, minimum over repeats of phase_s for k1 k2 k4 k8 (input key + in-flight wait), n8 (key, no wait)
and o1 (call-string key): T1/Tn = min k1 / min kn; o1/kn = old-key T1 over new-key Tn; visits kn/k1 (range over
repeats, each repeat against its own k1); waits and idle waits at k8 (range). Ledger check: every arm equal to k1,
k1 equal across repeats. Usage: speedup-fl.py <cse run dir> ...   prints Markdown."""
import collections, re, sys

def parse(run):
    rows, bad = collections.defaultdict(list), []
    for line in open(f"{run}/summary.txt"):
        f = line.split()
        if len(f) >= 5 and f[4].startswith("vs-r"):
            if not f[4].endswith("=equal"):
                bad.append(line.strip())
            continue
        d = dict(kv.split("=", 1) for kv in f[4:] if "=" in kv)
        d["rep"] = f[1]
        rows[(f[0], f[2], f[3])].append(d)
        if d.get("vs-k1") != "equal" or d.get("rc") != "0":
            bad.append(line.strip())
    return rows, bad

def rng(xs, fmt="{:.2f}"):
    lo, hi = min(xs), max(xs)
    return fmt.format(lo) if fmt.format(lo) == fmt.format(hi) else (fmt.format(lo) + "–" + fmt.format(hi))

for run in sys.argv[1:]:
    rows, bad = parse(run)
    loads = [float(m[1]) for m in re.finditer(r"load=([\d.]+)", open(f"{run}/cotenants.txt").read())]
    names = list(dict.fromkeys(n for (n, _, _) in rows))
    nrun = sum(len(v) for v in rows.values())
    print(f"## {run.rstrip('/').split('/')[-1]}\n\n{nrun} runs; ledger problems: {len(bad)}; 1-min load at run start "
          f"{min(loads):.2f}–{max(loads):.2f}\n" + "".join("\n  " + b for b in bad[:10]))
    print("| program | flag | reps | k1 s | T1/T2 | T1/T4 | T1/T8 | T1/T8 no wait (n8) | o1 s | o1/k1 | o1/k8 |"
          " visits k2/k1 | k8/k1 | n8/k1 | k8 waits (idle) |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for n in names:
        for fl in ("off", "i011"):
            if (n, fl, "k1") not in rows:
                continue
            m = {a: min(float(d["phase_s"]) for d in rows[(n, fl, a)]) for a in ("k1", "k2", "k4", "k8", "n8", "o1")}
            k1v = {d["rep"]: int(d["node_visits"]) for d in rows[(n, fl, "k1")]}
            vr = lambda a: rng([int(d["node_visits"]) / k1v[d["rep"]] for d in rows[(n, fl, a)]])
            w = [int(d["waits"]) for d in rows[(n, fl, "k8")]]
            iw = [int(d["idle_waits"]) for d in rows[(n, fl, "k8")]]
            print(f"| {n} | {fl} | {len(k1v)} | {m['k1']:.2f} | {m['k1']/m['k2']:.2f} | {m['k1']/m['k4']:.2f} | "
                  f"{m['k1']/m['k8']:.2f} | {m['k1']/m['n8']:.2f} | {m['o1']:.2f} | {m['o1']/m['k1']:.1f} | "
                  f"{m['o1']/m['k8']:.1f} | {vr('k2')} | {vr('k8')} | {vr('n8')} | {rng(w, '{}')} ({rng(iw, '{}')}) |")
    print()
