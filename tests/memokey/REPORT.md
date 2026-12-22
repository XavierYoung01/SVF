# D-086: exact memo keyed on the function's input (Boss #7598)

Branch `research/memo-input-key`, off trunk d3bd3661. Flag `AE_MEMO_INPUT_KEY=1`; off by default. Binary
`parallel-dep-20261207/bin/ae-memokey-ps1` (commit 41ebb555); `ae-memokey-ps2` adds only the print-only
`AE_EXACT_MEMO_CHECK_VARS` diagnostic. Runs: `parallel-dep-20261207/dep-order/det/memokey-ps/`.

## The key

- Kept from trunk's key: the entry input (state, defined values, memory support, routes, layout generation,
  GEP revision) and the formals' CallPE values, compared exactly as before.
- Dropped: the call string. The key is the callee unit, plus the activation's depth when k is finite.
- Every stored input of a key is kept, and a probe hits any identical one. With one input per key, a function
  called with inputs A, B, A, B would never hit (tiny/alt.c); trunk's call-string key avoids this only because each
  call string keeps its own entry.

### Depth (from the 21 e2fsck cases)

- In all 21 cases (11 flag-off, 10 `AE_I011=1`; 老鹰 data, trunk 5e015c4c) one run sits at depth 4 = k and the
  other at depth 2 or 3. The depth-4 run caps every call it makes (no child activations); the shallower one runs
  its callees. No pair differs between two depths below k.
- `capCall` reads `callContext().size()`, and that is the only use of the call string inside a body besides the
  memo-contexts table (below). So the depth is the information that changes the result.
- Choice: the depth itself. A finer key, the remaining budget k − depth clipped at the callee's call-tree height,
  would merge depths that cannot reach the cap. On the 老鹰 e2fsck data, the best depth-aware key saves 3,380
  (flag off) and 4,345 (`AE_I011=1`) more visits than the plain depth, about 2% of the run. Not worth a static
  call-height computation now.
- With k = ∞ the depth is not in the key.

## Rows: what a hit restores and what it skips

- The ledger is keyed by (node, statement, kind) with no context. A row is May if any visit alarmed (one pass in
  the paper configuration). A skipped body's visits and alarms equal those of the stored run with the same input
  and depth, which are already in the ledger. Check mode (below) shows the stored exit can hold extra top-valued
  cells that a re-run lacks, so a hit is at most less precise than a full run; no ledger row moved.
- A hit restores the exit's tables (trace, defined values, memo-contexts, memory support) into this activation's
  frame and sets the producer, as trunk's hits do. Return sites read the exit through the call's frame.
- Callee contexts: nested callees are not run, so their frames under this frame stay empty. Only later
  activations of the same frame read those frames (the component memo's previous run), and they then miss.
- Recursion caps (D-076) depend on the call site only. Depth caps are in the key. The capped-target set is read
  only by the post pass (off in the paper flags), and a hit's stored run recorded the same targets.
- memo-contexts: the exit's slot keeps the stored run's call string. Only non-overlay heads read that table
  (`componentCovered`), and a callee exit is always an overlay node.
- `lastActivationContext_` is set before the probe, as on trunk.

## Validation

1. **Tiny cases** (EXPECTED.md; predictions written before the runs): memo counts as predicted in all five cases,
   flag off and `AE_I011=1`. Ledgers identical on, off and check. Under `AE_I011=1` the rows bite: wrap3b L8 is
   Safe only through the hit's restored return value; depth.c L5 stays May with the depth key and turns Safe
   under the unsound `nodepth` control.
2. **regress** (`regress-ps` worktree at b0da6b1, all 13 modes, one binary as AE/AE_C/AE_D):
   - All 1,440 ledgers are byte-identical, key on vs off, flag off and `AE_I011=1`.
   - The flag-off build also equals trunk d3bd3661 (same counts, ledgers identical).
   - Input-key hits occur in the C and d- modes: 36 cross-path hits, 6% fewer visits.
3. **Five programs**, paper flags (e2fsck k=4; table from `compare.py`, runs in `memokey-ps/big/`):
   - Every ledger is byte-identical, key on vs off.
   - No row is stronger than with the exact memo off (`AE_EXACT_MEMO=0`), and row identities are the same.
   - Wall times and RSS were taken at load 6–46 and are not measurements.

| program | flag | visits off → on | fewer | hits off → on (cross-path) | misses off → on | stored inputs (most per key) |
|---|---|---|---|---|---|---|
| e2ps | off | 179,838 → 17,059 | 90.5% | 218 → 193 (155) | 429 → 49 | 49 (19) |
| e2ps | i011 | 112,473 → 25,389 | 77.4% | 231 → 223 (144) | 270 → 73 | 73 (17) |
| panel | off | 1,883,276 → 26,168 | 98.6% | 23,347 → 2,125 (1,842) | 28,062 → 297 | 297 (18) |
| panel | i011 | 475,980 → 33,035 | 93.1% | 7,451 → 2,606 (2,188) | 6,613 → 371 | 371 (26) |
| barcode | off | 262,319 → 62,870 | 76.0% | 2,792 → 1,067 (880) | 1,857 → 194 | 194 (8) |
| barcode | i011 | 449,917 → 230,704 | 48.7% | 4,291 → 3,241 (2,713) | 2,645 → 605 | 605 (43) |
| udlfb | off | 229,348 → 42,192 | 81.6% | 3,864 → 1,100 (842) | 2,752 → 387 | 387 (35) |
| udlfb | i011 | 313,799 → 62,256 | 80.2% | 5,730 → 1,630 (1,011) | 3,378 → 670 | 670 (46) |
| e2fsck | off | 187,361 → 153,221 | 18.2% | 2,039 → 2,390 (932) | 1,619 → 1,072 | 1,072 (71) |
| e2fsck | i011 | 202,276 → 175,760 | 13.1% | 1,589 → 2,058 (721) | 1,745 → 1,229 | 1,229 (68) |

- Hits fall on the small programs because a hit high in the call tree skips the probes below it.
- The 老鹰 estimate for this rule (skip a run whose input matches an earlier run of the same function) on the frozen
  build was 90.5 / 98.6 / 76.0 / 81.8 / 17.7%. Measured on flag-off trunk: 90.5 / 98.6 / 76.0 / 81.6 / 18.2%.

### Depth on the real program

- e2fsck with the unsound `nodepth` key: 991 / 781 cross hits (vs 932 / 721).
- 17 rows (flag off) and 32 rows (`AE_I011=1`) vanish, all May or Unknown except one Safe. They sit in
  profile_free_file, e2fsck_set_bitmap_type and ext2fs_clear_feature_journal: functions reached only from a
  shallower run, which hit a depth-4 run that had capped their calls. No row moves the other way.

### Check mode (`AE_EXACT_MEMO_CHECK`: every hit re-runs its body and the exits are compared)

- `rerun=empty` differences: the re-run never wrote the exit, so there is nothing to compare (check-mode artifact).
  memo-contexts differences that come only from the call string are counted apart (`check_context_only`).
- Exits that both exist but differ, with flag-off trunk: 0 on e2ps, panel, barcode and udlfb; e2fsck 200.
  Trunk's own call-string key gives the same kind on e2fsck (117).
- Under `AE_I011=1`, with the input key: e2ps 24, panel 24, barcode 570, udlfb 3, e2fsck 574. With trunk's
  call-string key: e2ps 9.
- Every such difference has one shape. The stored exit holds one to six cells (o2 black hole, or char objects)
  with a top-ish value, and the re-run's exit lacks them. Lifetimes never differ.
- It is not the I011 per-base defaults (`AE_INIT_NODEFAULT=1` leaves them). The external-global and unrouted-read
  observers only record. Not chased further; no ledger row is affected on any program.

## Times

Not taken yet: the load was 6–46 throughout. `timing.sh` is armed (each run waits for a 1-minute load below 3,
min of 3, load logged per run in `memokey-ps/timing/driver.log`).
