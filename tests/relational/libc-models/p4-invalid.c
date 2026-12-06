typedef __SIZE_TYPE__ size_t;
extern size_t strlen(const char *);
static volatile char sink;

int main(void)
{
    char buf[2];
    buf[0] = 'a';
    buf[1] = 'b';
    size_t n = strlen(buf); /* target: no in-bounds terminator */
    sink = buf[n];          /* target: cannot reuse an unproved read */
    return 0;
}
