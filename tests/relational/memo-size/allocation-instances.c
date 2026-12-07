#include <stddef.h>
#include <stdlib.h>

static __attribute__((noinline)) char *make_buffer(size_t size)
{
    return malloc(size);
}

int main(int argc, char **argv)
{
    char *first = make_buffer(4);
    char *second = make_buffer(64);
    second[32] = 1;
    first[8] = 1;
    return argv[argc] != 0;
}
