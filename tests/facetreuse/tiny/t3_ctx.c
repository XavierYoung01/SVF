int g(int n)
{
    int i, s = 0;
    for (i = 0; i < n; i++)
        s = s + i;
    return s;
}
int main(void) { return g(10) + g(20) + g(30); }
