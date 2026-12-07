#include <stdlib.h>

extern void svf_assert(int);

int main(void)
{
    if (!getenv("SVF_TEST_PATH"))
        svf_assert(1); /* default */
    return 0;
}
