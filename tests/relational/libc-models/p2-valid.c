extern void UNSAFE_LOAD(const void *);
static char *volatile sink;

int main(int argc, char **argv)
{
    if (argc > 0)
        argv[0] = 0; /* the bounds and contents of later slots still hold */

    for (int i = 1; i < argc; ++i)
        sink = argv[i]; /* target: bounded slot and non-null contents */
    UNSAFE_LOAD(argv[argc]); /* target: sentinel */
    return 0;
}
