# AE_WPO_CHECK (Boss #7760/#7764): W5 of a weak partial order over each function's WTO

Predictions written 2026-12-23 before the first run (00:16, wpo/driver.log). The first version of this file gave
wrong clock times (01:10, 01:35, 01:05); the run times below come from driver.log. Paper flags (run.sh, AE_D074=0), mem2reg'd bitcode.
A violation is a declared read v <- u with u after v in the WTO order and v not the head of a loop containing u.

| case | prediction |
|---|---|
| twophi | phi >= 1 (phi_j reads the latch and the j+=2 definition); control 0; route 0; other 0; side_entry_loops 0 |
| dowhile | control >= 1 (if.end's first node reads the latch branch), all cd_same_as_head; phi 0 or 1 (i's phi is the head if it is the header's first node); route 0 |
| irred | side_entry_loops 1; phi >= 1 or route >= 1 at the second entry (`mid`); control possible |
| memloop | route 0 (the memory phi for s sits at the header's first node, the head); phi 0; control 0 |
| barcode, udlfb, e2ps, panel, e2fsck | only phi, control and route (irreducible loops only); other = 0; scalar = 0 (SSA: a use of a later definition goes through a phi) |

## After the tiny runs (00:16-00:26, outcomes so far)

- twophi: phi=2 as predicted; but route=1 (not 0). memloop: route=2 (predicted 0). The prediction that loop-carried
  memory stops at the head was wrong: no memory phi event sits at the head, and the route stops at the loop's exit
  test instead (SparseObjGraph keeps loop exit tests as stops).
- dowhile: control=2, both cd_same_as_head, as predicted; plus route=3 and control_operand=1.
- irred: side_entry_loops=1, route=4.
- New question: can a route that skips the head let the loop stop before memory is stable? Prediction for
  listwalk.c (written before running): the cursor set at the exit test misses n5, the overflow row at
  `cur->data[4]` is Safe (false Safe) at the paper flags.
- listwalk outcome: all three overflow rows May (inconclusive: at field-limit 0 the struct cell mixes next and data).
- chain.c / chainreg.c (written before running): chain (global cursor) gives Safe at `d[4]` (false Safe) if the loop
  stops before the cursor set reaches n5; chainreg (register cursor, gathered at the head) gives May.
- chain / chainreg / chain12 outcome: May in every case (loop ran 5-6 passes; at field-limit 0 the cursor loads are
  coarse). No false Safe observed; the gap is in the stopping rule, not shown at the paper flags.

## Five programs (runs 00:20 and 00:26; AE_WPO_CHECK=exit, ps18 = this commit, paper flags, e2fsck k=4; recursive call
## cycles skipped, D-076 never analyses them)

| program | loops | side-entry loops | backward into head | W5 violations | route | control (same CD parents as head) | control operand | phi | scalar |
|---|---|---|---|---|---|---|---|---|---|
| e2ps | 19 | 0 | 382 | 1,135 | 770 | 114 (114) | 251 | 0 | 0 |
| panel | 23 | 0 | 379 | 265 | 235 | 11 (0) | 19 | 0 | 0 |
| barcode | 62 | 0 | 486 | 1,180 | 986 | 68 (68) | 126 | 0 | 0 |
| udlfb | 24 | 0 | 370 | 255 | 225 | 11 (0) | 19 | 0 | 0 |
| e2fsck | 208 | 2 | 2,232 | 4,654 | 4,272 | 134 (108) | 248 | 0 | 0 |

Prediction misses: route violations are not limited to irreducible loops; they are in ordinary loops on every
program (a loop-carried local in memory, e.g. `i++` stored at the latch and loaded at the loop test, has its route
stop at the loop's exit test, not at the head). Control reads whose block is not control-equivalent to the head
exist (panel 11, udlfb 11, e2fsck 26). phi = 0 on the programs (not mem2reg'd). The 3 scalar reads seen before the
recursive skip were in recursive call cycles.

## Two program examples (panel, source = pikos-src copy, whose lines match the bitcode)

- Route, lcd_write: `count` is a local kept in memory. The loop test `tmp___4 = count; count = count - 1UL;`
  (line 4366, reader 497, head 496) reads the value the previous pass stored. That route runs from the store around
  the body and stops at the loop's exit test, so the test reads it from later nodes, together with the branches the
  route passes (sources 614, 621, 628: `if (lcd_escape_len > 1)`, line 4331).
- Control, main: the harness loop `ldv_24293: switch (nondet())` leaves only through `goto ldv_final` in case 2
  (lines 5832, 5849). The case-2 block `if (ldv_state_variable_0 != 0)` (5825, reader 1846, head 1838) runs again
  only if the later tests at 5825:28, 5827, 5829, 5838 and 5847 chose to stay in the loop; it reads those tests
  directly. Its control parents differ from the head block's (cd_differs), so reading the head's reachability
  instead would not be the same fact.
