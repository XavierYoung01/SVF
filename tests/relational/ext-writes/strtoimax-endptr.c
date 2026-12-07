#include <inttypes.h>

extern void svf_assert(int);

/* As strtol-endptr, for a declaration without an extapi.c body: the alias
 * comes only from the PAG store at the return node. */
int main(void)
{
    char s[4], t[4];
    s[0] = '1';
    s[1] = '2';
    s[2] = 'a';
    s[3] = 0;
    t[0] = 'x';
    t[1] = 'y';
    t[2] = 0;
    char *e;
    strtoimax(s, &e, 10);
    *e = 0;
    svf_assert(s[2] == 'a');  /* May */
    svf_assert(t[1] == 'y');  /* Safe: e points into s only */
    return 0;
}
