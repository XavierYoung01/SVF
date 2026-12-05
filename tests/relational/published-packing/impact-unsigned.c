extern unsigned input(void);
extern void __VERIFIER_assert(int);

int main(void)
{
    unsigned b = input();
    unsigned a = b;
    unsigned i = input();
    if (i < b)
        __VERIFIER_assert(i < a);
    return 0;
}
