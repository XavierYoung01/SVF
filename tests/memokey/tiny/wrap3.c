/* D-086 tiny 1 (Boss #7598): a print_header_string-style wrapper reached from three call paths with one input. */
int tab[8];
int tab2[8];
int get(int i) { return tab[i]; }          /* L4: bo Safe (i = 3) */
int hdr(void) { return get(3); }
int a(void) { return hdr(); }
int b(void) { return tab2[hdr() + 7]; }    /* L7: bo Safe only if the restored exit returns 0 */
int main(void) { return a() + b() + hdr(); }
