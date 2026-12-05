#include <alloca.h>
#include <stdlib.h>

int main(void) {
    int n = rand();
    if (n < 1 || n > 10) return 0;
    char *p = alloca(n);
    p[5] = 0; // May: n can be at most 5.
    return 0;
}
