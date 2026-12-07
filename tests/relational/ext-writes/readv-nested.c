#include <string.h>
#include <sys/uio.h>

extern void svf_assert(int);

int main(int argc, char **argv)
{
    char data[8] = {0};
    struct iovec iov;
    iov.iov_base = data;
    iov.iov_len = sizeof data;
    readv(argc, &iov, 1);
    svf_assert(data[0] == 0); /* May: readv fills the buffer behind iov */
    return 0;
}
