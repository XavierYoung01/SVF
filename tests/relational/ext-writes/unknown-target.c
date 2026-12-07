#include <stdio.h>

extern void svf_assert(int);
extern void external_fill(char *p);

int main(int argc, char **argv)
{
    char buf[8] = {0};
    char *p = buf;
    sscanf(argv[0], "%p", (void **)&p); /* p now points to an unknown object (BlackHole) */
    external_fill(p);
    svf_assert(buf[0] == 0); /* May: p may point to buf */
    return 0;
}
