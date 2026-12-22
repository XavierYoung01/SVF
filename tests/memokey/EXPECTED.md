# D-086 input-key memo: predictions (written before the first run)

Boss #7598. Flag: `AE_MEMO_INPUT_KEY=1`. Paper flags (run.sh), one thread. "Off" is trunk's call-string key.
Counts are the exact memo's (`AE_EXACT_MEMO hits/misses`); every non-root callee activation probes once.

| case | k | off: misses / hits | on: misses / hits (cross) | rows |
|---|---|---|---|---|
| wrap3 | ∞ | 8 / 0 | 4 / 2 (2) | L4 bo Safe, L7 bo Safe; identical on/off |
| alt | ∞ | 4 / 0 | 2 / 2 (2), one key holding 2 inputs | L3 bo May; identical |
| depth | 3 | 4 / 0 | 4 / 0 | L5 bo May; identical |
| depthleaf | 3 | 3 / 0 | 3 / 0 | L4 bo Safe; identical |

Why:
- wrap3: a, hdr, get and b miss once each. hdr from b and from main has the input hdr had from a (tab is never
  written), so both hit and skip get. L7 reads hdr's return through the restored exit: Safe needs it to be 0.
- alt: get(1) and get(9) differ only in the formal. With one stored input per key the calls would alternate and
  never hit; keeping every input gives hits on the third and fourth calls.
- depth: mid at depth 2 runs leaf (i = 3); mid at depth 3 caps leaf (depth 4 > k), so i is unknown and L5 is May.
  Same input, two exits. With depth in the key both miss and L5 stays May.
  Control: `AE_MEMO_INPUT_KEY=nodepth` (unsound, reproducer only) drops the depth: mid at depth 3 hits the
  depth-2 run, 3 misses / 1 hit, and L5 becomes Safe, stronger than off. This shows the case bites.
- depthleaf: get calls nothing, so its result does not depend on depth, but the key still holds the depth:
  3 misses. Under `nodepth` it would be 2 / 1 with the same rows.

## Outcome of the first runs, and one added case

- Memo counts: all four cases as predicted, under both flag-off trunk and `AE_I011=1`.
- Ledgers: on, off and check identical in every case and flag.
- Row predictions were wrong as first written. At `-field-limit=0` a value reloaded from an `-O0` stack slot is any
  int, so every bo row was May. The cases are now built with `opt -passes=mem2reg` (as regress memo-key cases are).
  Flag-off trunk has no exact GEP offsets at `-field-limit=0` either, so the rows only bite under `AE_I011=1`:
  wrap3 L4 Safe, alt L3 May, depth L5 May (`nodepth`: Safe, so the case bites), depthleaf L4 Safe.
- wrap3 L7 stays May on and off, because the load of `tab[3]` is not exact, so it did not test the restored
  return value. Added wrap3b (prediction written before its run): get returns its argument; under `AE_I011=1`
  L4 Safe and L8 Safe (index 3 + 4), identical on/off; counts 8 / 0 off and 4 / 2 (2 cross) on, as wrap3.
- wrap3b outcome: as predicted (`AE_I011=1`: L4 Safe, L8 Safe; 8 / 0 off, 4 / 2 with 2 cross on; ledgers identical).
