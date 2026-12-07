#include <stddef.h>
#include <stdlib.h>

extern long unknown_index(void);

int main(void)
{
#if CASE == 1
    char buffer[1024];
    buffer[unknown_index()] = 1;
#elif CASE == 2
    int buffer[300];
    for (int index = 0; index <= 300; ++index)
        buffer[index] = 1;
#elif CASE == 3
    char *buffer = malloc(1024);
    buffer[unknown_index()] = 1;
#elif CASE == 4
    char buffer[1024];
    char *base = buffer;
    base[-1] = 1;
#elif CASE == 5
    char *buffer = malloc(1024);
    long index = -1;
    buffer[index] = 1;
#elif CASE == 6
    size_t size = unknown_index() == 0 ? 4096 : 8192;
    char *buffer = malloc(size);
    long index = 700;
    buffer[index] = 1;
#elif CASE == 7
    size_t size = unknown_index() == 0 ? 4096 : 8192;
    char *buffer = malloc(size);
    buffer[unknown_index()] = 1;
#elif CASE == 8
    char buffer[16];
    char *interior = buffer + 8;
    interior[-1] = 1;
#else
#error Unknown test case
#endif
    return 0;
}
