extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assert(int);

int main(void)
{
    int b = __VERIFIER_nondet_int();
    int a = b;
    __VERIFIER_assert(a <= b);
    int c = b;
    __VERIFIER_assert(c <= b);
    return 0;
}
