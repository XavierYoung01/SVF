extern unsigned __VERIFIER_nondet_uint(void);
extern void __VERIFIER_assert(int);

int main(void)
{
    unsigned b = __VERIFIER_nondet_uint();
    unsigned a = b;
    unsigned i = __VERIFIER_nondet_uint();
    if (i < b)
        __VERIFIER_assert(i < a);
    return 0;
}
