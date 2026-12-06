static char *volatile sink;

int main(int argc, char **argv)
{
    sink = argv[(long)argc + 1]; /* target: past the sentinel */
    if (argc > 1) {
        argv[1] = 0;
        return *argv[1]; /* target: a modified slot may be null */
    }
    return 0;
}
