#include <stddef.h>
#include <stdlib.h>

extern size_t offset(void);

int main(int argc, char **argv)
{
    size_t size = argc == 1 ? 4096 : 8192;
    char *buffer = malloc(size);
    buffer[offset()] = 1;
    return 0;
}
