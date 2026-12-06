/* A byte array and an int have different modeled cell layouts. */
extern void reach_error(void);
extern void *memcpy(void *, const void *, __SIZE_TYPE__);

int main(void)
{
    unsigned char bytes[sizeof(int)];
    bytes[0] = 0;
    bytes[1] = 1;
    bytes[2] = 0;
    bytes[3] = 0;
    int word = 0;
    memcpy(&word, bytes, sizeof(word));
    if (word == 256)
        reach_error();
    return 0;
}
