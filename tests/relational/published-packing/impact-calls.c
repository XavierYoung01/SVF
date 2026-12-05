extern int input(void);
extern void __VERIFIER_assert(int);

static int successor(int value)
{
    return value + 1;
}

int main(void)
{
    int x = input();
    int y = successor(x);
    __VERIFIER_assert(y > x);
    int u = input();
    int v = successor(u);
    __VERIFIER_assert(v > u);
    return 0;
}
