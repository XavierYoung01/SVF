# The work/span ceiling, idle waits and e2fsck's route setup (Boss #7670, #7644): 2026-12-22

Branch research/memo-input-key. The diagnostics are print-only and leave every ledger unchanged:
- 393aa1b6: `AE_PRE_LOOPSPAN` and the `slept_s` / `waited_s` totals.
- 4833267c: `AE_ROUTES_SPLIT`, per-target spans of indirect calls, and `slept_others_ready_s`.

Predictions and outcomes are in [EXPECTED-ceiling.md](EXPECTED-ceiling.md).

Sources:
- Spans: one-thread runs with AE_PRE_SPAN + AE_PRE_LOOPSPAN on CSE, repeat 1. The four small programs come from memokey-ls-ps-b2 (gx10 rerun; it agrees with the first run, memokey-ls-ps-b, within 0.05 on every whole-run parallelism). e2fsck comes from memokey-fl-ps-a2 (gx08).
- Idle waits: the k8 runs of the same two jobs, 3 repeats.
- The indirect-call bound and sleep with other work queued: the Mac (ls/*.s9, ls/*.k8r). Binary ae-0c62e9fe on CSE predates those two counters.
- Ratios agree between CSE and the Mac within a few percent wherever both exist.
- "Edge-free" means every edge inside a loop pass is removed, so a pass costs its longest task. This is an upper bound: most of those edges are real reads after writes.

## 0. e2fsck with the in-flight wait (CSE gx08, k=4, minimum of 3, load 1.1–3.0)

| flag | T1 s | T1/T2 | T1/T4 | T1/T8 | T1/T8 without wait | old-key T1 ÷ T8 | visits T8/T1 | waits at T8 (idle) |
|---|---|---|---|---|---|---|---|---|
| off | 71.59 | 0.99 | 1.12 | 1.39 | 1.36 | 1.6 | 1.00–1.01 | 24–25 (20–22) |
| AE_I011=1 | 69.57 | 0.99 | 1.22 | 1.40 | 1.38 | 1.5 | 1.01–1.02 | 18–19 (16–17) |

- All 38 ledgers equal T1's, and T1's ledger is equal across the 3 repeats.
- Without the wait, visits at T8 are 1.04–1.08× T1. The wait brings them to 1.00–1.02×, but the duplicates were few here, so the time gains only 1–2%.
- At 8 threads e2fsck reaches 81–87% of its work/span ceiling (1.60 and 1.73, section 3).
- At 2 threads there is no gain: user time is about equal to wall time, so the second thread is almost never busy. barcode and panel show the same at 2 threads; the cause is not yet known.

## 1. One loop holds almost all the work

| program | top outermost loop | share of work | comps per pass (on its critical path) | parallelism as built | edge-free |
|---|---|---|---|---|---|
| e2fsck | main@1681 (unix.c restart loop) | 89–91% | 1,046 (580–658) | 1.60–1.70 | 3.2–3.7 |
| barcode | main@9572 | 93–95% | 48 (37) | 1.40–1.49 | 1.41–1.50 |
| udlfb | main@1213 (harness loop) | 100% | 462 (29–30) | 3.70–3.93 | 3.84–4.60 |
| panel | main@1838 (harness loop) | 82–99% | 308 (25–26) | 1.87–3.00 | 1.91–3.07 |
| e2ps | main@273 and main@1211 | 44–49% and 33–37% | 112 (73–75) and 1,011 (418) | 1.86–2.05, 2.13–2.41 | 3.5–4.1, 9.7–10.3 |

The second and third outermost loops hold at most 3% each: e2fsck's PRS and profile_init, barcode's commandline loops. The DUG-named loops (e2fsck_pass1, dlfb_compress_hline, the encoders) are nested inside the top loop.

## 2. What bounds one pass: a chain through one dominant call

- **e2fsck:** the pass's critical path runs through `e2fsck_run` (CSE: 19.4 of the 45.0 s span with the flag off, 12.9 of 40.7 s with AE_I011=1), `check_super_block` (4.6–4.7 s) and the journal loop main@2176 (6.3–8.3 s, of which `e2fsck_check_ext3_journal` is 3.5–4.0 s). Inside `e2fsck_run`, the pass loop is one indirect call with 6 targets, the pass functions, run one after another: 12.4–18.5 s of span on CSE. On the Mac it is 13.4 s, of which the slowest target (pass1) is 7.2 s. Pass1's own loop has 1,837 components with 805–834 on a pass's critical path (parallelism 2.3–2.5).
- **barcode:** `Barcode_Encode_and_Print` holds 1.27 of the 1.32 s span. Inside it, `Barcode_Encode`'s loop calls 24 encoders through one indirect call, one after another: 0.74 s of span, of which the slowest encoder is 0.16 s.
- **udlfb:** only 30 of 462 components lie on a pass's critical path, and the loop already runs at 3.7–3.9. The chain is `dlfb_handle_damage` → `dlfb_render_hline` → `dlfb_compress_hline`'s loop, which holds 39–48% of the work. The loops along that chain run at 1.7–2.6.
- **panel:** `panel_attach` is on the critical path; `lcd_write`'s loop holds 56–59% of the work at 1.8–2.2.
- **e2ps:** main@273's critical path goes through its inner loop@594 (`newline`) and `newpage`. main@1211 is a 1,011-component pass with 418 components on its path.

## 3. Would the ceiling rise?

| program | as built | multi-target indirect calls run their targets at once | every loop pass edge-free (upper bound) | large merges split (AE_PRE_SPAN_B) |
|---|---|---|---|---|
| e2fsck off / i011 | 1.60 / 1.73 | ≈2.0 / 2.0 | 5.7 / 6.5 | 3.05 / 3.10 |
| barcode off / i011 | 1.52 / 1.44 | ≈4.3 / 4.9 | 2.3 / 2.2 | 1.67 / 1.64 |
| udlfb off / i011 | 3.69 / 3.93 | no such call | 5.6 / 7.9 | 5.5 / 6.0 |
| panel off / i011 | 2.96 / 1.93 | ≈3.4 / 2.2 | 4.1 / 2.9 | 3.0 / 2.0 |
| e2ps off / i011 | 2.05 / 1.87 | no such call | 4.6 / 4.4 | 2.8 / 2.3 |

- **Independent callees exist in one form: the targets of one indirect call.** Each target reads the same call-site state, and their exits are joined at the return, so no target depends on another's result. The bound assumes those calls lie on the critical path, which the loop data shows for `e2fsck_run` and `Barcode_Encode`. The e2fsck entry applies the Mac's split between the slowest target and the whole call (7.2 of 13.4 s) to the CSE span. Running them as tasks would need the same conflict checks as two calls in one DAG (shared callee slots, growths).
- **Sub-SCCs inside a pass already run in parallel where their read and write sets allow it.** Each pass is a task DAG. The edge-free column bounds what is left, and much of that is real dependence (e2fsck: 55–63% of a pass's components on its critical path).
- **Splitting large merges** (`AE_PRE_SPAN_B`, already in the span runs) is the other within-node source: merges over 64 or more objects are 34–40% of the work on e2fsck, 16–22% on udlfb, 18–24% on e2ps, 9–14% on barcode and under 2% on panel.

## 4. Second limit: idle waits sleep while other work is queued

At 8 threads (CSE, 3 repeats), the in-flight waits sleep for this share of the available thread time (8 × phase):

| program | flag off | AE_I011=1 |
|---|---|---|
| udlfb | 33–45% (4.3–5.8 s, about 3 of 8 threads asleep on average; about 0.2 s per wait) | 36–40% |
| panel | 16–18% | under 1% |
| barcode | 11% | 11% |
| e2ps | 3–5% | 2–3% |
| e2fsck | 0.5% (1.9–2.0 s of 410 thread-seconds) | 0.3% |

On the Mac, other task graphs had queued tasks at the start of 64–99% of that sleep: udlfb 98–99%, panel 89–96%, barcode 64–78%. So the waiting thread is idle while there is work it is not allowed to take. This likely accounts for part of udlfb's gap: T1/T8 is 1.72 against a ceiling of 3.7. On e2fsck the sleep is not material.

A cheap remedy, not built: wake a spare worker while a thread waits, so that 8 threads stay active.

## 5. e2fsck's serial route setup

This is 10.2 s on CSE and 7.75 s on the Mac. The Mac split, from `AE_ROUTES_SPLIT`:

| step | s | share |
|---|---|---|
| memory SSA + value-flow graph (SVF) | 1.73 (0.95 + 0.78) | 22% |
| lifetime/size route graph | 2.76 (collect 0.89, index 0.10, per-function walks 1.54, finalize 0.22) | 36% |
| content route graph | 3.26 (collect 1.34, index 0.16, per-function walks 1.44, finalize 0.32) | 42% |

- **Nearly trivial:** the lifetime/size route graph needs only points-to, not the value-flow graph. Building it on a second thread, while the value-flow graph and the content routes are built, takes setup from 7.75 to about 5.0 s.
  - This needs the two global switches (`DepCallPass`, `DepLifetimeSizeRoutes`) set before either build starts.
  - It also needs a TSan check that points-to queries are read-only while SVF attaches value-flow nodes to ICFG nodes.
- **Small but not trivial:** the per-function walks (3.0 s; the longest single function, main, takes 0.35 s) are independent per function. They share scratch fields and one route table, so they need per-thread scratch and per-function route buffers merged in function order. At 8 threads that is about 3.0 → 0.6 s.
- **Together:** about 7.75 → 4 s on the Mac (value-flow graph and content routes on one thread, about 3.9 s; lifetime/size routes on another, about 1.4 s), roughly 10 → 5 s on CSE.
- The SVF memory SSA and value-flow graph build is SVF library code and is not thread-safe as written.
