#!/usr/bin/env python3
"""Every timing number of sec-eval from the raw summary.txt of one run set (Boss #7895).
Usage: numbers.py <run-b dir> <run-a dir>   (det/memokey-ps/cse/memokey-fs3-ps-{b,a} for 440013b9,
memokey-fs2-ps-{b,a} for 424d46f3). Min over repeats of raw values; ratios from the raw minima.
Arms: dep_n = rfbN, ICFG_n = rfbcN, cs_1 = o1, key_1 = k1, RQ4: rfk8 neither, rfx8 sibling only, rfp8 spare only."""
import sys, collections
R = collections.defaultdict(list)
for run in sys.argv[1:]:
    for line in open(f"{run}/summary.txt"):
        f = line.split()
        if len(f) < 5 or f[4].startswith("vs-r"): continue
        d = dict(kv.split("=", 1) for kv in f[4:] if "=" in kv)
        R[(f[0], f[3])].append(d)
P = [("e2ps-4.34", "e2ps"), ("panel", "panel"), ("barcode-0.96", "barcode"), ("udlfb", "udlfb"),
     ("OSS__e2fsprogs-1.45.0__e2fsck.bc", "e2fsck")]
m = lambda p, a, k="phase_s": min(float(d[k]) for d in R[(p, a)])
rng = lambda p, a, k: (min(float(d[k]) for d in R[(p, a)]), max(float(d[k]) for d in R[(p, a)]))
print("## speedup table: dep1 s | T1/T2 T1/T4 T1/T8 | dep8 s | running_avg rfb8 range | process rfb1/rfb8 (real)")
for p, s in P:
    print(s, f"{m(p,'rfb1'):.2f}", *[f"{m(p,'rfb1')/m(p,a):.2f}" for a in ("rfb2", "rfb4", "rfb8")], f"{m(p,'rfb8'):.2f}",
          "%.1f-%.1f" % rng(p, "rfb8", "running_avg"), f"{m(p,'rfb1','real')/m(p,'rfb8','real'):.2f}",
          f"(real rfb1 {m(p,'rfb1','real'):.2f})")
print("## cf table: ICFG1 s | ICFG8 s | ICFG T1/T8 | ICFG1/dep1 | ICFG8/dep8 | visits rfbc1/rfb1 (min)")
for p, s in P:
    print(s, f"{m(p,'rfbc1'):.2f} {m(p,'rfbc8'):.2f} {m(p,'rfbc1')/m(p,'rfbc8'):.2f} {m(p,'rfbc1')/m(p,'rfb1'):.2f} "
          f"{m(p,'rfbc8')/m(p,'rfb8'):.2f} {m(p,'rfbc1','node_visits')/m(p,'rfb1','node_visits'):.2f}")
print("## ablation: both | neither (rfk8) | sibling only (rfx8) | spare only (rfp8), T1/T8 against rfb1")
for p, s in P:
    print(s, *[f"{m(p,'rfb1')/m(p,a):.2f}" for a in ("rfb8", "rfk8", "rfx8", "rfp8")])
print("## old: cs1 s | cs1/dep1 | cs1/dep8 | cs1/key1 time | cs1/key1 visits | cs1 real/dep8 real | key1/dep1 time")
for p, s in P:
    print(s, f"{m(p,'o1'):.2f} {m(p,'o1')/m(p,'rfb1'):.2f} {m(p,'o1')/m(p,'rfb8'):.2f} {m(p,'o1')/m(p,'k1'):.2f} "
          f"{m(p,'o1','node_visits')/m(p,'k1','node_visits'):.2f} {m(p,'o1','real')/m(p,'rfb8','real'):.2f} "
          f"{m(p,'k1')/m(p,'rfb1'):.3f}")
print("## visits dep8/dep1 range")
for p, s in P:
    v1 = m(p, "rfb1", "node_visits"); lo, hi = rng(p, "rfb8", "node_visits"); print(s, f"{lo/v1:.3f}-{hi/v1:.3f}")
print("## max spares over runs that print them:", max(int(d["spares"]) for v in R.values() for d in v if d.get("spares")))
