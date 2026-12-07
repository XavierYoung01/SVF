#include <stdio.h>
#include <stdlib.h>

extern void svf_assert(int);

int main(void)
{
    char *line = NULL;
    size_t cap = 0;
    getline(&line, &cap, stdin);
    svf_assert(line == NULL); /* May: getline stores a new buffer */
    svf_assert(cap == 0);     /* May: and its capacity */
    free(line);
    return 0;
}
