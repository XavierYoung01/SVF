extern int input(void);
extern void __VERIFIER_assert(int);

int main(void)
{
    int b = input();
    int x = b + 1;
    int w = b + 2;
    int y = input() ? x : w;
    __VERIFIER_assert(y > b);
    int z = input() ? x : input();
    __VERIFIER_assert(z > b);
    return 0;
}
