struct pair
{
    int a, b;
};

extern int input(void);

int main(void)
{
    int x = input(), y = input();
    struct pair obj;
    obj.a = x;
    obj.b = y;
    return obj.a ^ obj.b;
}
