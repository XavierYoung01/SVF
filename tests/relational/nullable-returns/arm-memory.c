#include <signal.h>
#include <stdint.h>
#include <unistd.h>

extern void reach_error(void);

static void error___0(const int *index_for_error)
{
    if (*index_for_error == 1)
        reach_error();
    static int diagnostic[2];
    diagnostic[*index_for_error] = 1;
}

static void handler(int signal_number)
{
    (void)signal_number;
}

static void new_pipe(void)
{
    int fd[2];
    int index_for_error = 1;
    void (*old)(int) = signal(SIGPIPE, handler);
    if ((intptr_t)old == -1)
        error___0(&index_for_error);
    (void)pipe(fd);
}

int main(void)
{
    new_pipe();
    return 0;
}
