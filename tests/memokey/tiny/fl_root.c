/* Boss #7644 tiny 4: a root recursive SCC (main calls itself, so its calls into its own SCC are not capped) that
   calls a non-recursive leaf with one input at every depth. */
int depth;
int leaf(int n)
{
    int s = 0;
    for (int i = 0; i < n; i++)
        s += i;
    return s;
}
int main(void)
{
    int t[64];
    int a = leaf(4);
    if (depth < 2)
    {
        depth++;
        main();
    }
    int b = leaf(4);
    t[(a + b) % 64] = 1; /* bo */
    return t[0];
}
