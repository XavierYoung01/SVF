/* Boss #7697 item 1, tiny 2: three targets write the same global g. Each target's write sits in its own activation
   (an overlay frame), so the target list still has no edge; the return site joins the three exits. */
int g;
void fa(int n) { for (int i = 0; i < n; i++) g = i; }
void fb(int n) { for (int i = 0; i < n; i++) g = 20 + i; }
void fc(int n) { g = n; }
void (*table[3])(int) = {fa, fb, fc};
int main(int argc, char **argv)
{
    int t[32];
    (void)argv;
    table[argc % 3](10);
    t[g] = 1; /* bo: g in [0,29] joined over the three exits: Safe only if every exit is joined */
    return t[0];
}
