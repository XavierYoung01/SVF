extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assert(int);

int main(void)
{
    int b = __VERIFIER_nondet_int();
    int x = b + 1;
    int w = b + 2;
    int y = __VERIFIER_nondet_int() ? x : w;
    __VERIFIER_assert(y > b);
    int z = __VERIFIER_nondet_int() ? x : __VERIFIER_nondet_int();
    __VERIFIER_assert(z > b);
    return 0;
}
