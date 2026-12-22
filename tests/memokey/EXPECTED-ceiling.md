# Work/span ceiling and idle waits (Boss #7670): predictions written 2026-12-22 ~21:13 (Mac clock), before the CSE runs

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

## Outcome (2026-12-22 ~21:30; CSE memokey-ls-ps-b for the four small programs, Mac ls/*.s9 for e2fsck and the
## indirect-call bound, Mac ls/*.k8r for sleep while other tasks were queued)

- Top loops: wrong shape. In every program one loop, main's outer loop, holds 82-100% of the work (e2ps: two of
  main's loops, 44-50% and 33-37%); the next outermost loops hold at most 3%. The DUG-named loops are nested inside it.
- Components on a pass's critical path: more than half for e2fsck (579-658 of 1,046), barcode (37 of 48) and e2ps's
  first loop (73-74 of 112); not for e2ps's second loop (418 of 1,011), udlfb (29-30 of 462) or panel (25-26 of 308).
- all_passes_free: e2fsck 3.7x the as-built parallelism, e2ps 2.2-2.4x, barcode 1.5-1.6x, udlfb 1.5-2.0x,
  panel 1.4-1.5x; barcode lowest in absolute terms (2.3), as predicted.
- slept_s: wrong. udlfb 35-39% of 8 x phase, panel (flag off) 17-21%, barcode 11%, e2ps 2-7%, panel (I011) ~1%.
