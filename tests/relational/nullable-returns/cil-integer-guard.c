#include <stdint.h>
#include <stdlib.h>

extern void svf_assert(int);
extern void SAFE_LOAD(const void *);
static char *global_result;

int main(void)
{
    char *local_result = getenv("SVF_TEST_PATH");
    if ((uintptr_t)local_result == 0)
        svf_assert(local_result == 0);
    else {
        SAFE_LOAD(local_result);
        svf_assert(local_result != 0);
    }

    global_result = local_result;
    if ((uintptr_t)global_result == 0)
        svf_assert(global_result == 0);
    else {
        SAFE_LOAD(global_result);
        svf_assert(global_result != 0);
    }
    return 0;
}
