#include <stddef.h>
#include <stdlib.h>

struct list
{
    char **items;
    size_t used;
};

static __attribute__((noinline)) void grow(struct list *list, size_t count)
{
    char **items = realloc(list->items, count * sizeof(*items));
    if (!items)
        return;
    list->items = items;
}

int main(int argc, char **argv)
{
    struct list list = {0};
    grow(&list, 1);
    if (list.items)
        list.items[0] = argv[0];
    grow(&list, 8);
    if (list.items)
        list.items[4] = argv[0];
    grow(&list, 1);
    if (list.items)
        list.items[4] = argv[0];
    return 0;
}
