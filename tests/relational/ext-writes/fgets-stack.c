#include <stdio.h>
#include <string.h>

extern void svf_assert(int);

int main(void)
{
    char buf[8];
    buf[0] = 'a';
    if (fgets(buf, sizeof buf, stdin))
        svf_assert(buf[0] == 'a'); /* May: fgets writes buf */
    return 0;
}
