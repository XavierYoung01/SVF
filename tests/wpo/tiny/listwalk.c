// Loop-carried memory that grows each pass: the global cursor walks a static list. Its route runs from the store at
// the end of the body to the loop's exit test, not through the head. After 5 steps cur is n5, whose data is b5[1],
// so cur->data[4] overflows. A head-only stability test can stop before cur's set reaches n5 (false Safe).
struct N { struct N* next; char* data; };
char b0[8], b1[8], b2[8], b3[8], b4[8], b5[1];
struct N n5 = {0, b5}, n4 = {&n5, b4}, n3 = {&n4, b3}, n2 = {&n3, b2}, n1 = {&n2, b1}, n0 = {&n1, b0};
struct N* cur;
int main(int argc, char** argv)
{
    cur = &n0;
    for (int i = 0; i < 5; i++)
        cur = cur->next;
    return cur->data[4];
}
