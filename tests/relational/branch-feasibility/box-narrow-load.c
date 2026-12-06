/* The error call is reachable on little-endian targets with 32-bit int. */
extern void reach_error(void);

int main(void)
{
    volatile int word = 256;
    signed char byte = *(volatile signed char *)&word;
    if (byte == 0)
        reach_error();
    return 0;
}
