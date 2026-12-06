/* One wide store changes several separately modeled byte fields. */
extern void reach_error(void);

int main(void)
{
    _Alignas(int) volatile struct { unsigned char a, b, c, d; } bytes = {0, 0, 0, 0};
    *(volatile int *)&bytes = 256;
    if (bytes.b == 1)
        reach_error();
    return 0;
}
