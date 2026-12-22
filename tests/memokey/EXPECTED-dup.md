# dup_stores (print-only counter, Boss #7621): predictions written before the run, 2026-12-22 18:5x

Counter: at a store under AE_MEMO_INPUT_KEY=1, an identical input (formals + ComponentInput) already stored by
another activation that ran concurrently with this one (both missed).

Hypothesis: the extra misses and visits at 2+ threads (CSE job 102196: barcode k1 194 misses / 62,870 visits ->
k2 298 / 116,302; udlfb off k1 387 / 42,192 -> k8 490 / 111,426) are concurrent duplicates.

Predictions (flag off, key on, Mac; counts vary run to run with timing):
- t1: dup_stores = 0 on every program.
- barcode t2: dup_stores ~ 100 (70-150), about the extra misses over t1 (104 on CSE).
- udlfb t8: dup_stores ~ 100 (60-150); e2ps t8: ~ 20 (10-40).
- dup_same_context = 0 everywhere (one frame per call string orders activations of one call string).
- Ledgers unchanged (the counter only reads).
