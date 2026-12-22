/* Boss #7644 tiny 2: siblings inside siblings (a print_header_string-style wrapper on several paths): mid(5) twice
   from main, leaf(5) twice inside each mid, and leaf(5) once more from main. */
int leaf(int n)
{
    int s = 0;
    for (int i = 0; i < n; i++)
        s += i;
    return s;
}
int mid(int n)
{
    int p = leaf(n);
    int q = leaf(n);
    return p + q;
}
int main(void)
{
    int t[64];
    int a = mid(5);
    int b = mid(5);
    int c = leaf(5);
    t[(a + b + c) % 64] = 1; /* bo */
    return t[0];
}
