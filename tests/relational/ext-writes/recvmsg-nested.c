#include <string.h>
#include <sys/socket.h>
#include <sys/uio.h>

extern void svf_assert(int);

int main(int argc, char **argv)
{
    char data[8] = {0};
    struct iovec iov;
    struct msghdr msg = {0};
    iov.iov_base = data;
    iov.iov_len = sizeof data;
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    recvmsg(argc, &msg, 0);
    svf_assert(data[0] == 0); /* May: msghdr -> iovec -> data */
    return 0;
}
