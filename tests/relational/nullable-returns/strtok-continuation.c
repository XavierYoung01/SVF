#include <string.h>

extern void svf_assert(int);
extern void prime_tokenizer(char *);

/* The analyzed translation unit starts after another unit primes strtok.
 * Keeping that call outside the module isolates the NULL-argument transfer. */
#ifdef SVF_FIXTURE_RUNTIME
void prime_tokenizer(char *text)
{
    (void)strtok(text, ",");
}
#endif

int main(void)
{
    char text[] = "a,b,c";
    prime_tokenizer(text);
    while (strtok(0, ","))
        svf_assert(1); /* continuation */
    svf_assert(1); /* exit */
    return 0;
}
