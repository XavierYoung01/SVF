#include <stdlib.h>

extern void svf_assert(int);

int main(void)
{
    int present = 1;
    if (!getenv("SVF_TEST_PATH"))
        present = 0;
    svf_assert(present == 1); /* false Safe when the NULL path is pruned */
    return 0;
}
