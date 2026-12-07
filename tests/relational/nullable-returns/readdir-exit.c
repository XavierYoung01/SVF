#include <dirent.h>

extern void svf_assert(int);

int main(void)
{
    DIR *directory = opendir(".");
    if (!directory)
        return 0;
    while (readdir(directory))
        ;
    svf_assert(1); /* exit */
    closedir(directory);
    return 0;
}
