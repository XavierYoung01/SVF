extern int input(void);

int main(void)
{
    int x = input(), y = input(), z = input();
    if (x || y || z)
        return 1;
    return 0;
}
