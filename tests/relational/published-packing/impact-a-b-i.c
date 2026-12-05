/* Oh et al., PLDI 2014, Section 6. b and c are unconstrained input values. */
extern int input(void);
extern void __VERIFIER_assert(int);

int main(void)
{
    int b = input();
    int a = b;
    int c = input();
    int i;
    for (i = 0; i < b; ++i)
    {
        __VERIFIER_assert(i < a);
        __VERIFIER_assert(i < c);
    }
    return 0;
}
