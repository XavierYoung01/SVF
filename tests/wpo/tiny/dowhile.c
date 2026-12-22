// A do-while whose body has an if: if.end is control-equivalent to the header and its block is control-dependent
// on the latch branch, which comes after it in the loop.
int g;
int main(int argc, char** argv)
{
    int i = 0;
    do {
        if (argc > 3)
            g = i;
        i++;
    } while (i < argc);
    return g;
}
