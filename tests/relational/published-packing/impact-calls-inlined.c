extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assert(int);

int main(void)
{
    int x = __VERIFIER_nondet_int();
    int value1 = x;
    int y = value1 + 1;
    __VERIFIER_assert(y > x);
    int u = __VERIFIER_nondet_int();
    int value2 = u;
    int v = value2 + 1;
    __VERIFIER_assert(v > u);
    return 0;
}
