extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assert(int);
__attribute__((always_inline)) static inline void exercise(int x,int c) {
    (void)c;
    int a=x,b=x+1; for(int i=0;i<4;++i) {a++;b++;} __VERIFIER_assert(!!(b==a+1));
}
int main(void) {
    int x = __VERIFIER_nondet_int();
    int c = __VERIFIER_nondet_int();
    if (x < 0 || x > 10 || c < 0 || c > 3) return 0;
    exercise(x, c);
    return 0;
}
