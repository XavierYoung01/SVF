#include <string.h>

int main(int argc, char **argv)
{
    (void)argv;
    char buffer[] = "az";
    char *match = strchr(buffer, argc > 1 ? 'z' : 'a');
    if (match == 0)
        return 0;
    return match[2]; /* overflow only when the result is at offset one */
}
