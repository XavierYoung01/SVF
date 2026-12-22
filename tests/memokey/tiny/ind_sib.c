/* Boss #7697 item 1 with the in-flight wait (barcode b8 extra visits): a target that calls a sibling target with
   the same input. W calls H(n) from the state H gets as a target, so one run of H serves both, at one thread and
   at n threads. The in-flight test took a running H whose call string is a prefix of the caller's for an ancestor;
   the sibling target H has the call string of the indirect call, a prefix of W's call to H, so W re-ran H instead
   of waiting for it (skip_ancestor, one extra miss). The activation test sees that H is not on W's stack. */
int g, a[64];
void H(int n)
{
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            a[(i + j) % 64] = i * j;
    g = n;
}
void W(int n) { H(n); }
void (*table[2])(int) = {H, W};
int main(int argc, char **argv)
{
    int t[32];
    (void)argv;
    table[argc % 2](10);
    t[g] = 1; /* bo: g = 10 on both paths */
    return t[0];
}
