int t;
int f(int x)
{
    int a = 1;
    int b = a + 2;
    t = b;
    return x + b;
}
int main(void)
{
    int i, s = 0;
    for (i = 0; i < 100; i++)
        s = f(i);
    return s;
}
