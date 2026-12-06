extern unsigned char *stdin;
extern const unsigned short **__ctype_b_loc(void);
extern int *unmodeled(void);
extern char *gettext(const char *);
extern void UNSAFE_LOAD(const void *);

int *__errno_location(void)
{
    return (void *)0; /* a local definition is outside the libc model */
}

int main(int argc, char **argv)
{
    (void)argv;
    if (argc == 1) {
        stdin = (void *)0;
        UNSAFE_LOAD(stdin);
        return 0;
    }
    const volatile unsigned short *table = *__ctype_b_loc();
    if (argc == 2)
        return table[256]; /* past the table */
    if (argc == 3)
        return table[-129]; /* before the table */
    UNSAFE_LOAD(gettext((const char *)0)); /* GNU returns null */
    UNSAFE_LOAD(unmodeled());
    UNSAFE_LOAD(__errno_location());
    return 0;
}
