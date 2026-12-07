// Option C (Room #2002, #2010): under AE_ACT_EMPTY=1 AE_ENTRY_CALLER=1 a callee's
// entry joins only its activating call site.
//  - pick() is called with 20 and with 3: buf[b] is Safe only under C (v2.x
//    joins [3, 20] at the second activation).
//  - f() runs its call to g() as a top-level component. In the second iteration
//    the call's input is unchanged, so the memo would skip it; g's last
//    activation then came from main's g(100), and f's return site, a separate
//    component, would read that exit. C refuses that hit (split_refused).
int buf[10];
int sink;

static int pick(int i) { return i; }

static int g(int x) { return x; }

static void f(void)
{
    int r = g(4);
    sink = buf[r + 5]; // in bounds with r = 4; out of bounds with g(100)'s exit
}

int main(void)
{
    int a = pick(20);
    if (a < 10)
        sink = a;
    int b = pick(3);
    sink = buf[b];
    for (int k = 0; k < 3; k++)
    {
        f();
        sink = g(100);
    }
    return 0;
}
