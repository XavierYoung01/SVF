/* Room #3033/#3045: a memo hit on a phi must key its incoming edge condition
 * and the operand of a null comparison. As in miniupnpd's fill_request, the
 * loop's first two Box iterations pass 0 (i/2 is still 0), later ones [0,1]
 * or {null, &one}. Link with phi-pick.c built with mem2reg. */
int pick_int(int c);
int pick_ptr(int* p);
static int one = 1;

int main(int argc, char** argv)
{
    int buf[1] = {0};
    for (int i = 0; i < argc; ++i)
    {
        int a = pick_int(i / 2);
        buf[a] = 1; /* a is 2 from i = 2 on: out of bounds */
        int b = pick_ptr(i / 2 ? &one : 0);
        buf[b] = 1; /* b is 2 from i = 2 on: out of bounds */
    }
    return buf[0] + (argv != 0);
}
