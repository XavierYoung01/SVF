static const int tags[] = {1, 1, 1, 1, 2, 0};
static int values[6];

int main(void)
{
    const int *tag = tags;
    int index;
    while (*tag)
    {
        if (*tag == 2)
            index = 5;
        ++tag;
    }
    values[index] = 1;
    return values[5];
}
