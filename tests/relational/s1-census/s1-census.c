/* Controls for the S1 census (AE_S1_LATE_FIELDS).
 *
 * A walk over a base (here the string copy in setstring) updates only the
 * fields the base has when the walk runs. A field created on that base later
 * misses the walk's effect.
 *
 * CASE 1 (late): setstring walks the heap buffer while it has only its first
 * field; the strlen afterwards creates the byte fields it scans. The census
 * must report late fields on the buffer.
 *
 * CASE 2 (field first): the same program with a strlen before setstring, so
 * the byte fields exist when the walk runs and the later strlen reuses them.
 * The census must report zero.
 *
 * CASE 3 (unknown target): a store through a pointer loaded from fresh heap
 * walks every cell that exists (all_cells_walk=1); the buffer indexed
 * afterwards gets its fields only then, on a base with no fields at the walk.
 * The census must report them as late.
 */
#include <stdlib.h>
#include <string.h>

static char a4[4];

static void setstring(char *destination, const char *text)
{
    strcpy(destination, text);
}

int main(int argc, char **argv)
{
    (void)argv;
#if CASE == 3
    int **slot = malloc(sizeof *slot);
    if (!slot)
        return 0;
    **slot = 1;
    char *late = malloc(16);
    if (!late)
        return 0;
    late[argc & 7] = 1;
    return late[(argc + 1) & 7];
#endif
    char *buffer = malloc(16);
    if (!buffer)
        return 0;
#if CASE == 2
    buffer[15] = 0;
    a4[strlen(buffer) & 3] = 1;
#endif
    setstring(buffer, argc > 1 ? "abc" : "ab");
    size_t length = strlen(buffer);
    a4[length] = 0;
    return a4[2];
}
