/* Room #3033/#3045: pick() is built with mem2reg so its result is a phi
 * whose incoming edges are guarded: by an integer test (pick_int) and by a
 * null comparison (pick_ptr). */
__attribute__((noinline)) int pick_int(int c)
{
    int flags = 0;
    if (c)
        flags = 2;
    return flags;
}

__attribute__((noinline)) int pick_ptr(int* p)
{
    int flags = 0;
    if (p != 0)
        flags = 2;
    return flags;
}
