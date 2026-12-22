# Work/span ceiling and idle waits (Boss #7670): predictions written 2026-12-22 ~21:40, before the CSE runs

Diagnostics (print-only, binary 1eeec782 + this commit): AE_PRE_LOOPSPAN with AE_PRE_SPAN at one thread gives, per loop
head, work (wall with callees), span (head and loop machinery serial plus each pass's DAG span), free span (each pass
costs its longest task: every edge inside a pass removed, an upper bound), components on each pass's critical path;
and all_passes_free, the whole-run span with every loop pass edge-free. AE_MEMO_INFLIGHT now also prints slept_s
(seconds waits slept) and waited_s (seconds from a wait's start to its entry), summed over threads.

Mac smoke run (e2ps, flag off): span parallelism 1.99, all_passes_free 4.49; main's two outer loops (heads 273, 1211)
each run 3 passes with 74 of 112 and 418 of 1011 components on the critical path of a pass.

Predictions (CSE, flag off and AE_I011=1):
- The top outermost loops are those AE_PRE_DUG named (e2fsck main and e2fsck_pass1 inside e2fsck_run, udlfb
  dlfb_compress_hline's callers, barcode's encoders, e2ps main), with 40-90% of the phase in the top 3 (inclusive).
- Most components of a pass lie on its critical path (more than half), so passes are long chains.
- all_passes_free parallelism: 2-3x the as-built span parallelism (e2ps 4.5 on the Mac); barcode lowest.
- slept_s at 8 threads: under 5% of 8 x phase time on every program (waits are 11-49 per run).
