extern long input(void);
extern void *malloc(unsigned long);
extern char *strcpy(char *, const char *);

int main(void)
{
    long index = input();
    if (index < 1)
        return 0;
    long size = index + 1;
    char *a = malloc(size);
    char *b = malloc(size);
    char *p = a;
    if (input())
        p = b;
    size = 1;
    p[index] = 0;
    __builtin_memcpy(p, a, index);
    strcpy(p, "x");
    return 0;
}
