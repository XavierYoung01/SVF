// An irreducible loop: entered at `top` by fall-through and at `mid` by goto. The global g is loop-carried memory.
int g;
int a[10];
int main(int argc, char** argv)
{
    int i = argc;
    if (argc > 2)
        goto mid;
top:
    a[i % 10] = 1;
mid:
    g = g + 1;
    i++;
    if (i < 100)
        goto top;
    return a[0] + g;
}
