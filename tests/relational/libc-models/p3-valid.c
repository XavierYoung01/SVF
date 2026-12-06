extern int getopt(int, char *const [], const char *);
extern int optind;

static char *volatile sink;

int main(int argc, char **argv)
{
    if (argc == 0)
        return 0;
    (void)getopt(argc, argv, "v");
    sink = argv[optind]; /* target: within the vector, including the sentinel */
    return 0;
}
