extern long __VERIFIER_nondet_long(void);
extern void *malloc(unsigned long);
extern char *strcpy(char *, const char *);

int main(void)
{
    long index = __VERIFIER_nondet_long();
    if (index < 1)
        return 0;
    long size = index + 1;
    char *a = malloc(size);
    char *b = malloc(size);
    char *p = a;
    if (__VERIFIER_nondet_long())
        p = b;
    size = 1;
    p[index] = 0;
    __builtin_memcpy(p, a, index);
    strcpy(p, "x");
    return 0;
}
