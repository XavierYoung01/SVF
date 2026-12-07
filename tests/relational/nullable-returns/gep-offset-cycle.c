#include <stdlib.h>

int main(int argc, char **argv)
{
    (void)argv;
    double *buffer = malloc(36 * sizeof(*buffer));
    if (!buffer)
        return 0;

    double *row = buffer;
    for (int j = 1; j < argc; ++j)
        row += 6;

    *row = 1.0;
    free(buffer);
    return 0;
}
