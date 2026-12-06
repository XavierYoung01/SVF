/* The zero prefix covers the pointer and leaves the following field alone. */
extern void reach_error(void);
extern void *memset(void *, int, __SIZE_TYPE__);

struct record
{
    int *pointer;
    int sentinel;
};

int main(void)
{
    int initial = 1;
    struct record value;
    value.pointer = &initial;
    value.sentinel = 7;
    memset(&value, 0, sizeof(value.pointer));
    if (value.pointer != 0)
        reach_error();
    if (value.sentinel != 7)
        reach_error();
    return 0;
}
