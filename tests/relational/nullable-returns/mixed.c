/* An indirect call with one internal and one external (modelled) target.
   The external target's result is unknown, so `s == 7` must be May. */
#include <stdlib.h>
#include <string.h>
extern void reach_error(void);
extern int nondet(void);
int one(const char* s) { (void)s; return 1; }
size_t len1(const char* s) { (void)s; return 1; }
int apply(int (*f)(const char*)) { return f("5"); }
int main(void)
{
    int (*fp)(const char*) = one;
    if (nondet()) fp = atoi;
    int s = fp("5");
    if (s == 7) reach_error();          /* line 15: May (atoi) */
    int t = apply(fp);
    if (t == 7) reach_error();          /* line 17: May, call inside an overlay function */
    size_t (*lp)(const char*) = len1;
    if (nondet()) lp = strlen;
    size_t u = lp("abcdef");
    if (u == 6) reach_error();          /* line 21: May (strlen) */
    int (*only)(const char*) = atoi;
    int v = only("5");
    if (v == 7) reach_error();          /* line 24: May (external only, no RetPE) */
    return 0;
}
