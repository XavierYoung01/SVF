#include <stdlib.h>

extern void svf_assert(int);

/* Room #2297/#2300: strtol sets *endptr inside its source string. */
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
    strtol(s, &e, 10);
    *e = 0;                   /* writes s[2] at run time */
    svf_assert(s[2] == 'a');  /* May: e may point anywhere in s, not only at s[0] */
    svf_assert(t[1] == 'y');  /* Safe: e points into s only */
    return 0;
}
