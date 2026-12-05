#include <stddef.h>

extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assert(int);
extern void unknown_effect(void);
extern void *memcpy(void *, const void *, size_t);

int g;

int main(void)
{
    g = __VERIFIER_nondet_int();
    int a = g, source = a, destination = a;
    memcpy(&destination, &source, sizeof destination);
    __VERIFIER_assert(a == g);
    __VERIFIER_assert(source == g);
    __VERIFIER_assert(destination == g);
    unknown_effect();
    __VERIFIER_assert(a == g);
    return 0;
}
