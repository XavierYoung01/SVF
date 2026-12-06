extern int index_from_input(void);

int main(int argc, char **argv)
{
    if (argc >= 2)
        argv[1] = "x";
    int i = index_from_input();
    if (i < 0 || i > argc)
        return 0;
    char *arg = argv[i];
    return arg[0]; /* target: the unknown slot can be the sentinel */
}
