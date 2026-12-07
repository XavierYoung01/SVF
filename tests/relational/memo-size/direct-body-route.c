static __attribute__((noinline)) int inspect(const int *entry)
{
    int value = 0;
    for (int i = 0; i < 2; ++i)
        value = *entry;
    return value;
}

extern void reach_error(void);

int main(void)
{
    int slots[] = {0, 1};
    for (int i = 0; i < 2; ++i)
        if (inspect(&slots[i]) == 1)
            reach_error();
    return 0;
}
