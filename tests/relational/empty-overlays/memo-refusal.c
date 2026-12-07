// Empty overlays: refused memo hits become misses and recomputes (Room #1893).
// main's loop calls fill from one call site, so fill's components hit the
// memo entries of the previous call on every later fixpoint iteration of
// main's loop. run.sh refuses every hit with AE_ACT_EMPTY_REFUSE_EVERY=1:
// each refused hit must run the component again, so the ledger equals v2.2
// and the memo-off run, AE_ACT_EMPTY_P1 reports hits_refused > 0, and
// covered_refusals stays 0 (actCovered aborts on a refusal).
// The store is reachable in every call: fill's entry joins the live call
// sites in main (flag 1 and flag 0), so the flag-0 calls see flag in [0,1].
int a[8];

void fill(int n, int flag)
{
    for (int i = 0; i < n; i++)
        if (flag > 0)
            a[i] = i;
}

int main(void)
{
    fill(5, 1);
    for (int k = 0; k < 3; k++)
        fill(5, 0);
    return a[4];
}
