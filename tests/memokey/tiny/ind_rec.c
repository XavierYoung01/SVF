/* Boss #7697 item 1, tiny 3: one target recurses (fr), and another (fs) calls it too. A recursive function keeps
   shared slots, so fr and fs conflict and stay in order; fp touches neither and runs beside them. */
int depth;
int fr(int n) { depth = n; return n <= 0 ? 0 : 1 + fr(n - 1); }
int fs(int n) { return fr(n) + 1; }
int fp(int n) { int s = 0; for (int i = 0; i < n; i++) s += 2; return s; }
int (*table[3])(int) = {fr, fs, fp};
int main(int argc, char **argv)
{
    int t[64];
    (void)argv;
    int r = table[argc % 3](5);
    t[r % 64] = 1; /* bo */
    t[depth % 64] = 2; /* bo */
    return t[0];
}
