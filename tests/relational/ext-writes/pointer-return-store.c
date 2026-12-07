extern void svf_assert(int);
extern int *external_table(void);

/* Room #2297/#2300 census: an unmodelled pointer return with an empty
 * Andersen set used as a store target counts in
 * empty_pts_returns_stored_through. Under the premise (an unresolved pointer
 * reaches no program object) the store leaves `a` alone. */
int main(void)
{
    int a = 1;
    int *p = external_table();
    p[1] = 5;
    svf_assert(a == 1);   /* Safe under the premise */
    return 0;
}
