#include <stddef.h>
#include <stdlib.h>

static __attribute__((noinline)) void visit(size_t size)
{
    char *allocation = malloc(size);
    for (int i = 0; i < 2; ++i)
        allocation[i + 7] = 1;
}

int main(int argc, char **argv)
{
    for (int i = 0; i < 2; ++i)
        visit(i == 0 ? 4 : 64);
    return argv[argc] != 0;
}
