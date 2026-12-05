extern int input(void);
extern void __VERIFIER_assert(int);

int main(void)
{
    int b = input();
    int a = b;
    __VERIFIER_assert(a <= b);
    int c = b;
    __VERIFIER_assert(c <= b);
    return 0;
}
