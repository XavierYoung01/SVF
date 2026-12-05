extern int input(void);
extern void __VERIFIER_assert(int);

int main(void)
{
    int y = input();
    int z = input();
    int x = y + z;
    int a = x;
    __VERIFIER_assert(y < a);
    return a;
}
