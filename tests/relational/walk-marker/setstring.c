#include <stddef.h>
#include <stdlib.h>
#include <string.h>

static const char source[16] = "AAAAAAAAAAAAAAA";
static volatile size_t slot = 3;
static char sink[8];

static void setstring(char *buffer, int copy)
{
#if BOUNDED_ZERO
    __builtin_memset(buffer, 0, 8);
#elif LOOP_WALK
    memcpy(buffer, source, sizeof(source));
#elif STORE_FIRST
    if (!copy)
        buffer[slot] = 5;
    else
        memcpy(buffer, source, sizeof(source));
#else
    if (copy)
        memcpy(buffer, source, sizeof(source));
    else
        buffer[slot] = 5;
#endif
}

int main(int argc, char **argv)
{
    char *buffer = malloc(sizeof(source));
    if (!buffer)
        return 1;

#if LOOP_WALK
    for (int i = 0; i < argc; ++i)
        setstring(buffer, argc != 1);
#else
    setstring(buffer, argc != 1);
#endif

#if EXTRA_JOIN
    if (argc > 2)
        sink[0] = 1;
    else
        sink[0] = 2;
#endif

    // Read the late field after the branch, return, and any extra join.
    const unsigned char offset =
#if BOUNDED_ZERO || LOOP_WALK
        (unsigned char)strlen(buffer);
#else
        buffer[slot];
#endif
    sink[offset] = 0;
    return sink[0];
}
