; __VERIFIER_assert(a + b < c);
; The source atom adds no pair among a, b, c. Under D-052 the comparison
; can still pair the separate IR coordinate %sum with %c.
declare i32 @__VERIFIER_nondet_int()
declare void @__VERIFIER_assert(i32)
define i32 @main() {
entry:
  %a = call i32 @__VERIFIER_nondet_int()
  %b = call i32 @__VERIFIER_nondet_int()
  %c = call i32 @__VERIFIER_nondet_int()
  %keepb = icmp eq i32 %b, 0
  %keepc = icmp eq i32 %c, 0
  %sum = add i32 %a, %b
  %cmp = icmp slt i32 %sum, %c
  %arg = zext i1 %cmp to i32
  call void @__VERIFIER_assert(i32 %arg)
  ret i32 0
}
