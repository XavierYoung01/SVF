#include <stdlib.h>

int main(void) {
    char *p = malloc(10);
    p[5] = 0; // Safe: the allocation always has ten bytes.
    free(p);
    return 0;
}
