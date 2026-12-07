#include <string.h>
#include <sys/socket.h>

extern void svf_assert(int);

int main(int argc, char **argv)
{
    unsigned char buf[16] = {0};
    int table[4] = {0, 0, 0, 0};
    recv(argc, buf, sizeof buf, 0);
    int i = buf[0];
    svf_assert(i == 0); /* May: recv writes buf */
    table[i] = 1;       /* buffer overflow: May */
    return table[0];
}
