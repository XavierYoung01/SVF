extern int __VERIFIER_nondet_int(void);
extern int *__VERIFIER_nondet_pointer(void);
extern void *memset(void *, int, unsigned long);
extern void __VERIFIER_assert(int);

int main(void)
{
    int b = __VERIFIER_nondet_int();
    int a = b;
    int i = __VERIFIER_nondet_int();
    if (i < b)
    {
        __VERIFIER_assert(i < a);
        memset(&a, 0, sizeof a);
        __VERIFIER_assert(i < a);
        a = b;
        __VERIFIER_assert(i < a);
        *__VERIFIER_nondet_pointer() = 1;
        __VERIFIER_assert(i < a);
    }
    return 0;
}
