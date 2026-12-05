extern int input(void);
extern int *unknown_target(void);
extern void mutate(int *);
extern void __VERIFIER_assert(int);

int main(void)
{
    int b = input();
    int a = b;
    int i = input();
    if (i < b)
    {
        __VERIFIER_assert(i < a);
        mutate(&a);
        __VERIFIER_assert(i < a);
        a = b;
        __VERIFIER_assert(i < a);
        *unknown_target() = 1;
        __VERIFIER_assert(i < a);
    }
    return 0;
}
