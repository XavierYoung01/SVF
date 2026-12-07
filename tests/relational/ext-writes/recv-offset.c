#include <string.h>
#include <sys/socket.h>

extern void svf_assert(int);

int main(int argc, char **argv)
{
    char buf[16] = {0};
    recv(argc, buf + 4, 8, 0);
    svf_assert(buf[0] == 0);  /* Safe: before the written range */
    svf_assert(buf[5] == 0);  /* May: written */
    svf_assert(buf[13] == 0); /* Safe: after the written range */
    return 0;
}
