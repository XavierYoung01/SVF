#include <stddef.h>

extern int __VERIFIER_nondet_int(void);
extern void *malloc(size_t);
extern void *memcpy(void *, const void *, size_t);

int main(void)
{
    int n = __VERIFIER_nondet_int();
    if (n < 3 || n > 16)
        return 0;
    char *buffer = malloc(n);
    char data[16] = {0};
    char *view = __VERIFIER_nondet_int() ? buffer : buffer + 1;
    int count = n - 2;
    memcpy(view, data, count);
    return 0;
}
