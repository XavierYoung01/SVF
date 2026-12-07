#include <stdlib.h>

static const int tags[] = {1, 1, 1, 1, 2, 0};

int main(void)
{
    const int *tag = tags;
    int *buffer = malloc(6 * sizeof(*buffer));
    while (*tag)
    {
        if (*tag == 2)
            free(buffer);
        ++tag;
    }
    buffer[1] = 1;
    return 0;
}
