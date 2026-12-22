/* Boss #7644 tiny 1: two sibling calls with one input. The calls touch no common storage, so the DAG leaves them
   unordered and at 2+ threads they can run at the same time. */
int sum(int n)
{
    int s = 0;
    for (int i = 0; i < n; i++)
        s += i;
    return s;
}
int main(void)
{
    int t[64];
    int a = sum(10);
    int b = sum(10);   /* same input as the line above: a sibling, not an ancestor */
    t[a % 64] = 1;     /* bo */
    t[b % 64] = 2;     /* bo */
    return t[0];
}
