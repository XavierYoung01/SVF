int main(int argc, char **argv)
{
    if (argc >= 2)
        argv[1] = "x";
    char *last = argv[argc];
    return last[0]; /* target: argv[argc] can still be null */
}
