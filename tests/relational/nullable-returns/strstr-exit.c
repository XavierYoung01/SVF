#include <string.h>

extern void svf_assert(int);

int main(int argc, char **argv)
{
    (void)argv;
    char text[] = "abc";
    while (strstr(text, argc > 1 ? "a" : "z"))
        text[0] = 'z';
    svf_assert(1); /* exit */
    return 0;
}
