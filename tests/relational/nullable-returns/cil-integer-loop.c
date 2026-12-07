#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern void svf_assert(int);
static char *global_result;

int main(void)
{
    char buffer[32];
    char *local_result;
    do {
        local_result = fgets(buffer, sizeof(buffer), stdin);
    } while ((uintptr_t)local_result != 0);
    svf_assert(local_result == 0);

    char text[] = "abc";
    do {
        global_result = strstr(text, "a");
        text[0] = 'z';
    } while ((uintptr_t)global_result != 0);
    svf_assert(global_result == 0);
    return 0;
}
