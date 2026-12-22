/* D-086 tiny 1b: as wrap3, but get returns its argument, so L8 is Safe only if the hit's restored exit gives 3. */
int tab[8];
int tab2[8];
int get(int i) { return tab[i] > 0 ? i : i; }   /* L4: bo Safe (i = 3) */
int hdr(void) { return get(3); }
int a(void) { return hdr(); }
int b(void) { int r = hdr(); return r; }
int main(void) { return a() + b() + tab2[hdr() + 4]; }   /* L8: bo Safe (index 7) */
