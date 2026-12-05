extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assert(int);

static int successor(int value)
{
    return value + 1;
}

int main(void)
{
    int x = __VERIFIER_nondet_int();
    int y = successor(x);
    __VERIFIER_assert(y > x);
    int u = __VERIFIER_nondet_int();
    int v = successor(u);
    __VERIFIER_assert(v > u);
    return 0;
}
