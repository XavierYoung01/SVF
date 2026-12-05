extern int input(void);
int global;

int main(void)
{
    int a = input();
    int b = input();
    int c = input();
    int d = input();
    if (!(a < b && c < d))
        return 1;
    if (a < global)
        return 2;
    return 0;
}
