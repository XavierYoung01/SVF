/* v2.2 widening keeps the head's address sets of the widen-delay iteration
 * (Room, 2026-12-07): a pointer walking a table stops after 3 elements. Only
 * element 4 has env set, so the overflow below is reachable. */
struct opt { int option; char *env; };
struct opt table[] = {{1, 0}, {2, 0}, {3, 0}, {4, 0}, {5, "x"}, {0, 0}};
int main(void)
{
    char buffer[4];
    struct opt *p = table;
    while (p->option)
    {
        if (p->env)
            buffer[p->option] = 0;
        p++;
    }
    return buffer[0];
}
