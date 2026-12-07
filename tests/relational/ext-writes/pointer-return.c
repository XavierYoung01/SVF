extern void svf_assert(int);
extern int *external_table(void);

int main(void)
{
    int *p = external_table();
    int x = p[1];         /* the GEP on p is a null-dereference query */
    svf_assert(x == 0);   /* May: p reads as an unknown object, not an empty set */
    return 0;
}
