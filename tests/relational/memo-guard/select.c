/* Room #3033/#3037/#3045: a memo hit on a select must key its condition.
 * As in miniupnpd's perform_stun/fill_request: the loop's first two Box
 * iterations call pick(0) (i/2 is still 0), later ones pass [0,1]. Without
 * the condition in the key, the select's [0,0] result is put back. */
__attribute__((noinline)) static int pick(int c)
{
    return c ? 2 : 0;
}

int main(int argc, char** argv)
{
    int buf[1] = {0};
    for (int i = 0; i < argc; ++i)
    {
        int flags = pick(i / 2);
        buf[flags] = 1; /* flags is 2 from i = 2 on: out of bounds */
    }
    return buf[0] + (argv != 0);
}
