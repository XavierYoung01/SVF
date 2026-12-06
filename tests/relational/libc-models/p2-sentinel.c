extern void svf_assert(int);

int main(int argc, char **argv)
{
    svf_assert(argv[argc] == 0); /* verify the value of the startup sentinel */
    return 0;
}
