/* Model the GNU/Linux ABI and leave byte values unconstrained. */
extern unsigned char *stdin, *stdout, *stderr;
extern const unsigned short **__ctype_b_loc(void);
extern int *__errno_location(void);
extern char *gettext(const char *);
extern char *ngettext(const char *, const char *, unsigned long);
extern void SAFE_LOAD(const void *);
extern signed char input;

int main(void)
{
    SAFE_LOAD(stdin);
    SAFE_LOAD(stdout);
    SAFE_LOAD(stderr);
    SAFE_LOAD(__errno_location());
    SAFE_LOAD(__ctype_b_loc());
    const volatile unsigned short *table = *__ctype_b_loc();
    SAFE_LOAD(gettext("one"));
    SAFE_LOAD(ngettext("one", "many", 2));
    return table[-128] | table[255] | table[input]; /* both table endpoints */
}
