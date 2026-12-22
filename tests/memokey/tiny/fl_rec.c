/* Boss #7644 tiny 3: the same input recursing into itself. f(n) calls f(n); g calls f twice and is itself called
   twice with one input. */
int f(int n)
{
    if (n > 0)
        return f(n) + 1; /* same input as this activation's own */
    return 0;
}
int g(int n)
{
    return f(n) + f(n);
}
int main(void)
{
    int t[64];
    int a = g(3);
    int b = g(3);
    t[(a + b) % 64] = 1; /* bo */
    return t[0];
}
