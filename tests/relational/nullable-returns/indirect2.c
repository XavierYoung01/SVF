/* P2: an indirect call with two targets. Each target's activation commits a
   record at the call node; the return site must join them. With only the
   last target's record, one of the two asserts would turn Safe. */
extern void reach_error(void);
extern int nondet(void);
int add1(int x) { return x + 1; }
int add100(int x) { return x + 100; }
int apply(int (*f)(int), int x) { return f(x); } /* the indirect call sits in an overlay function */
int main(void)
{
    int (*fp)(int) = nondet() ? add1 : add100;
    int r = apply(fp, 1);
    if (r == 2) reach_error();   /* May only with add1's exit */
    if (r == 101) reach_error(); /* May only with add100's exit */
    if (r == 50) reach_error();  /* control: interval join gives May in Box */
    int s = fp(1);               /* the same, from main (a root: shared records) */
    if (s == 2) reach_error();
    if (s == 101) reach_error();
    return 0;
}
