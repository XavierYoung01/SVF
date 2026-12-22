/* D-086 tiny 3 (k = 3): the same input at depth 2 and depth 3. At depth 3 the call to leaf (depth 4) is capped,
   so i is unknown and L5 can overflow; at depth 2 leaf runs and i = 3. */
int tab[8];
int leaf(void) { return 3; }
int mid(void) { int i = leaf(); return tab[i]; }   /* L5: bo May (from the depth-3 run) */
int w(void) { return mid(); }
int main(void) { return mid() + w(); }
