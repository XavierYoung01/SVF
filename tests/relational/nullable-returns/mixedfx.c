/* Side effects of an external target reached through a function pointer. */
#include <string.h>
extern void reach_error(void);
extern int nondet(void);
void* nocopy(void* d, const void* s, size_t n) { (void)s; (void)n; return d; }
int main(void)
{
    void* (*cp)(void*, const void*, size_t) = nocopy;
    if (nondet()) cp = memcpy;
    char dst[4] = {0, 0, 0, 0};
    char src[4] = {9, 9, 9, 9};
    cp(dst, src, 4);
    if (dst[0] == 9) reach_error();   /* line 13: May (memcpy writes) */
    void* (*cp2)(void*, const void*, size_t) = memcpy;
    char d2[4] = {0, 0, 0, 0};
    cp2(d2, src, 4);
    if (d2[0] == 9) reach_error();    /* line 17: May (external only) */
    return 0;
}
