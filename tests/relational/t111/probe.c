extern void __assert_fail(const char*, const char*, unsigned int, const char*);
void reach_error() { __assert_fail("0", "probe.c", 3, "reach_error"); }
void __VERIFIER_assert(int cond) { if (!cond) { reach_error(); } }
int __VERIFIER_nondet_int();
int main() {
  int n = __VERIFIER_nondet_int();
  int i = 0, k = 0;
  while (i < n) { i++; k++; }
  if (!(i <= 20)) reach_error();
  if (!(k <= 20)) reach_error();
  return 0;
}
