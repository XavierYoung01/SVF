#include <stdio.h>
#include <string.h>

extern void svf_assert(int);

int main(int argc, char **argv)
{
    char a[8] = {0};
    char b[8] = {0};
    char src[8] = {1, 1, 1, 1, 1, 1, 1, 1};
    char *p = a;
    char *q = b;
    sscanf(argv[0], "%p", (void **)&p); /* unknown destination (BlackHole) */
    sscanf(argv[0], "%p", (void **)&q);
    memcpy(p, src, sizeof src);
    memset(q, 7, 4);
    svf_assert(a[0] == 0); /* May: memcpy may write a */
    svf_assert(b[0] == 0); /* May: memset may write b */
    return 0;
}
