/* The first typed read observes the zeroed allocation. */
extern void reach_error(void);
extern void *calloc(__SIZE_TYPE__, __SIZE_TYPE__);

int main(void)
{
    int *value = calloc(1, sizeof(*value));
    if (value && *value != 0)
        reach_error();
    return 0;
}
