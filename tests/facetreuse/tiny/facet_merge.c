void *malloc(unsigned long n);
void free(void *p);
int main(void)
{
    int i, s = 0;
    char *p;
    for (i = 0; i < 100; i++) {
        p = malloc(8);
        p[0] = 1;
        s = s + p[0];
        free(p);
    }
    return s;
}
