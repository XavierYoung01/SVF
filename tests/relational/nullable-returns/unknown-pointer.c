extern void svf_assert(int);
extern char *g_hash_table_lookup(const void *, const void *);
extern char **unknown_pointer_slot(void);

int main(void)
{
    const char *from_memory = *unknown_pointer_slot();
    if (from_memory == 0)
        svf_assert(1); /* unknown memory NULL edge */
    else
        svf_assert(1); /* unknown memory nonnull edge */

    const char *p = g_hash_table_lookup(0, 0);
    if (p == 0)
        svf_assert(1); /* unknown NULL edge */
    else {
        svf_assert(1); /* unknown nonnull edge */
        return p[1]; /* checked query: unknown referent */
    }
    return 0;
}
