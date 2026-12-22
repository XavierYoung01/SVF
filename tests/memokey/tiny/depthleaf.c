/* D-086 tiny 4 (k = 3): a leaf reached at depth 2 and depth 3 with one input. Depth is in the key, so the
   second run misses although it calls nothing (the cost of keying on depth instead of the remaining budget). */
int tab[8];
int get(void) { return tab[2]; }           /* L4: bo Safe */
int w(void) { return get(); }
int main(void) { return get() + w(); }
