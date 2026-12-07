#include <stdlib.h>

static int through_callee(const char *p)
{
    return p[1]; /* checked query: callee GEP */
}

int main(void)
{
    const char *p = getenv("SVF_TEST_PATH");
    volatile int direct = p[1]; /* checked query: caller GEP */
    return direct + through_callee(p);
}
