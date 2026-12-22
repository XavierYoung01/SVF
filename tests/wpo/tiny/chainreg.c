// A pointer chain n0 -> n1 -> ... -> n5 -> b5[1]; control: the cursor is a register (a phi at the head), gathered into the head snapshot;
// a memory route that skips the loop head. After 5 steps cur == &n5 and d == b5, so d[4] overflows.
char b5[1];
void *n5 = b5, *n4 = &n5, *n3 = &n4, *n2 = &n3, *n1 = &n2, *n0 = &n1;

int main(int argc, char** argv)
{
    void** cur = &n0;
    for (int i = 0; i < 5; i++)
        cur = (void**)*cur;
    char* d = (char*)*cur;
    return d[4];
}
