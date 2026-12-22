// A pointer chain n0 -> ... -> n12 -> b12[1] walked 12 steps by a global cursor (memory route that skips the head).
// After the loop cur == &n12 and d == b12, so d[4] overflows. Safe here would be a false Safe.
char b12[1];
void *n12 = b12;
void *n11 = &n12;
void *n10 = &n11;
void *n9 = &n10;
void *n8 = &n9;
void *n7 = &n8;
void *n6 = &n7;
void *n5 = &n6;
void *n4 = &n5;
void *n3 = &n4;
void *n2 = &n3;
void *n1 = &n2;
void *n0 = &n1;
void** cur;
int main(int argc, char** argv)
{
    cur = &n0;
    for (int i = 0; i < 12; i++)
        cur = (void**)*cur;
    char* d = (char*)*cur;
    return d[4];
}
