void *malloc(unsigned long n);
int f(int a)
{
    int j, s = 0;
    for (j = 0; j < a; j++)
        s = s + j;
    return s;
}
int main(void)
{
    int i, x = 0;
    char *p;
    for (i = 0; i < 10; i++) {
        p = malloc(i + 1);
        x = x + f(5);
    }
    return x + (p != 0);
}
