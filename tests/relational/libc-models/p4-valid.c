typedef __SIZE_TYPE__ size_t;
extern size_t strlen(const char *);
static volatile char sink;

int main(void)
{
    char buf[4];
    buf[0] = 'a';
    buf[1] = 'b';
    buf[2] = '\0';
    size_t n = strlen(buf); /* target: checked complete read */
    sink = buf[n];          /* target: known terminator */
    return 0;
}
