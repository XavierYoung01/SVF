# Boss #7697: predictions before each run (PS, 2026-12-22)

## Item 3: why the second thread idles at T2 (written 22:20, before the CSE probe memokey-idle-ps)

Hypothesis, from the code and a Mac smoke test (load 37, so shares only): the own-DAG wait in `pre::run` (Boss #5469).
A thread that runs a DAG takes its first root itself and pushes the rest; at T2 the one worker takes the pushed root.
When that root is the long task (main's loop), the owner finishes its short task and sleeps until its DAG is done.
It may run only its own DAG's tasks, so it cannot take the tasks the worker's nested DAGs push. One thread works.
Mac smoke test, panel off T2: the owner slept 2.08 s of a 2.09 s phase in one sleep; worker idle 0.006 s.

Predictions for CSE, key on + wait on, AE_PRE_IDLE=1, one repeat:
- barcode, panel, e2fsck at T2: own_wait_slept_s is 70–100% of phase_s; worker_idle_s under 5% of phase_s;
  own_wait_slept_others_queued_s within 10% of own_wait_slept_s.
- udlfb at T2 (T1/T2 = 1.47): own_wait_slept_s under 50% of phase_s.
- At T8 the summed own-wait sleep is 1–3 thread-equivalents (sum ÷ phase), because each level whose long task
  was taken by another thread parks its owner.
- AE_PRE_IDLE costs under 2% of phase (i1 vs k1, i2 vs k2).
- So the cause is not item 1's (serial indirect targets). It is the same family as item 2: a thread parked in a wait
  that may not take other DAGs' tasks. A spare worker per parked thread would cover both waits.
