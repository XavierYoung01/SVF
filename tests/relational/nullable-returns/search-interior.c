#include <string.h>

int main(int argc, char **argv)
{
    (void)argv;
    char buffer[] = "az";
    char *match = strchr(buffer, argc > 1 ? 'z' : 'a');
    if (match == 0)
        return 0;
    volatile int direct = match[2]; /* overflow only at an interior match */
    char *next = match + 1;
    return direct + next[1]; /* the uncertainty survives the earlier GEP */
}
