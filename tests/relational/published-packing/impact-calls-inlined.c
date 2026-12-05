extern int input(void);
extern void __VERIFIER_assert(int);

int main(void)
{
    int x = input();
    int value1 = x;
    int y = value1 + 1;
    __VERIFIER_assert(y > x);
    int u = input();
    int value2 = u;
    int v = value2 + 1;
    __VERIFIER_assert(v > u);
    return 0;
}
