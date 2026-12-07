#include <stdlib.h>

extern void svf_assert(int);

int main(void)
{
    char *p = malloc(16);
    if (!p)
        svf_assert(1); /* allocation-success assumption prunes this edge */
    return 0;
}
