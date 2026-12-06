extern int getopt(int, char *const [], const char *);
extern int optind;

static char *volatile sink;

int main(int argc, char **argv)
{
    if (argc == 0)
        return 0;
    (void)getopt(argc, argv, "v");
    optind = argc + 1;
    sink = argv[optind]; /* target: the explicit store overrides the postcondition */
    return 0;
}
