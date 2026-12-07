static const char text[256] = {
    [0 ... 254] = 'x',
    [255] = 0,
};

int main(void)
{
    const char *p = text;
    while (*p)
        ++p;
    return *p;
}
