#include <stdlib.h>

int main(void) {
    int n = rand();
    if (n < 1 || n > 10) return 0;
    char *p = malloc(n);
    p[5] = 0; // May: n can be at most 5.
    free(p);
    return 0;
}
