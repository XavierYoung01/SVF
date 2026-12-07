#include <stddef.h>
#include <stdlib.h>
#include <string.h>

static const char source[16] = "AAAAAAAAAAAAAAA";
static volatile size_t slot = 3;
static volatile char sink;

static void setstring(char *buffer)
{
    memcpy(buffer, source, sizeof(source));
}

int main(int argc, char **argv)
{
    char *buffer = malloc(sizeof(source));
    if (!buffer)
        return 1;
    setstring(buffer);

    // One route bypasses the first load. Neither load writes buffer.
    if (argc == 1)
        sink = ((volatile char *)buffer)[slot];
    return ((volatile char *)buffer)[slot];
}
