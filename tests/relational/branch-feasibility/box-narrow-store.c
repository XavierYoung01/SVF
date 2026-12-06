/* The error call is reachable on little-endian targets with 32-bit int. */
extern void reach_error(void);

int main(void)
{
    volatile int word = 0;
    *(volatile signed char *)&word = -128;
    if (word == 128)
        reach_error();
    return 0;
}
