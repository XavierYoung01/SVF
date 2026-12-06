/* A four-byte fill of 1 is 0x01010101, rather than the integer 1. */
extern void reach_error(void);
extern void *memset(void *, int, __SIZE_TYPE__);

int main(void)
{
    int word = 0;
    memset(&word, 1, sizeof(word));
    if (word == 0x01010101)
        reach_error();
    return 0;
}
