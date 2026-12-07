#include <stdio.h>

extern void svf_assert(int);

int main(void)
{
    char buffer[32];
    while (fgets(buffer, sizeof(buffer), stdin))
        ;
    svf_assert(1); /* exit */
    return 0;
}
