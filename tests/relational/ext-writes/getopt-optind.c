#include <unistd.h>

extern void svf_assert(int);

int main(int argc, char **argv)
{
    int c;
    optind = 1;
    while ((c = getopt(argc, argv, "ab")) != -1)
        ;
    svf_assert(optind == 1); /* May: getopt advances optind */
    return 0;
}
