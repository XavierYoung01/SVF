/* Boss #7697 item 1, tiny 1: three targets of one indirect call write three different globals. Their callee sets
   do not meet, so the target list has no edge and at 2+ threads the targets can run at the same time. */
int ga, gb, gc;
void fa(int n) { for (int i = 0; i < n; i++) ga = i; }
void fb(int n) { for (int i = 0; i < n; i++) gb = i + 1; }
void fc(int n) { for (int i = 0; i < n; i++) gc = i + 2; }
void (*table[3])(int) = {fa, fb, fc};
int main(int argc, char **argv)
{
    int t[16];
    (void)argv;
    table[argc % 3](10);
    t[ga] = 1; /* bo: ga in [0,9] */
    t[gb] = 2; /* bo: gb in [0,10] */
    t[gc] = 3; /* bo: gc in [0,11] */
    return t[0];
}
