static const int tags[] = {1, 1, 1, 1, 2, 0};
static int values[6];

int main(void)
{
    const int *tag = tags;
    int *selected = 0;
    while (*tag)
    {
        if (*tag == 2)
            selected = values + 5;
        ++tag;
    }
    if (selected)
        selected[0] = 1;
    return values[5];
}
