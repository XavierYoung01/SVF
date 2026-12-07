#include <stdlib.h>

extern void svf_assert(int);

static char *slot;

int main(void)
{
    char *p = getenv("SVF_TEST_PATH");
    slot = p;

    if (!p)
        svf_assert(p == 0); /* NULL SSA edge */
    else
        svf_assert(p != 0); /* nonnull SSA edge */

    if (slot == 0)
    {
        svf_assert(slot == 0); /* NULL memory edge */
        return 0;
    }

    svf_assert(slot != 0); /* nonnull memory edge */
    return *slot; /* guarded load */
}
