#!/usr/bin/env python3
"""Boss #7670: summarise AE_PRE_LOOPSPAN output. Usage: loopspan.py <err file> [...]
Per file: whole-run work, span, all-passes-free span; then the top outermost loops (depth 0) by work with their
share of work, passes, components, critical tasks per pass, parallelism as built and with passes edge-free, and
the components with the most time on the critical path."""
import re, sys
for path in sys.argv[1:]:
    t = open(path).read()
    m = re.search(r"AE_PRE_SPAN work=([\d.]+) span=([\d.]+) parallelism=([\d.]+)", t)
    W, S = float(m[1]), float(m[2])
    fr = re.search(r"all_passes_free span=([\d.]+) parallelism=([\d.]+)", t)
    b = re.search(r"b_parallelism=([\d.]+)", t)
    print(f"## {path.split('/')[-1]}: work {W:.2f} s, span {S:.2f} (parallelism {W/S:.2f}); all passes edge-free "
          f"{float(fr[1]):.2f} ({fr[2]}); large merges split {b[1]}")
    loops, cur = [], None
    for line in t.splitlines():
        m = re.match(r"AE_PRE_LOOPSPAN loop (.*)", line)
        if m:
            cur = dict(kv.split("=", 1) for kv in m[1].split())
            cur["comps_list"] = []
            loops.append(cur)
        elif cur is not None and line.startswith("AE_PRE_LOOPSPAN   comp="):
            m = re.match(r"AE_PRE_LOOPSPAN   comp=(\d+) (\S+) total=([\d.]+) on_critical=([\d.]+)", line)
            cur["comps_list"].append((m[2], float(m[3]), float(m[4])))
    top = [l for l in loops if l["depth"] == "0"][:3]
    deeper = [l for l in loops if l["depth"] != "0"][:4]
    for l in top + [None] + deeper:
        if l is None:
            print("  nested (depth > 0), by work:")
            continue
        w, s, f = float(l["work"]), float(l["span"]), float(l["free_span"])
        crit = sorted(l["comps_list"], key=lambda c: -c[2])[:3]
        cs = ", ".join(f"{n} {c:.2f}" for n, _, c in crit if c > 0)
        print(f"- d{l['depth']} {l['fun']}@{l['head']}: {w:.2f} s = {100*w/W:.0f}% of work; {l['passes']} passes over {l['runs']} runs; "
              f"{l['comps']} comps, {l['critical_tasks_per_pass']} on a pass's critical path; parallelism {w/s if s > 0 else 0:.2f}, "
              f"edge-free {w/f if f > 0 else 0:.2f}; head/widening {float(l['head_own']):.2f} s; critical: {cs}")
    print()
