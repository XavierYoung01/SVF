; A direct assert with an integer-encoded negated compound guard. Three
; disjoint two-coordinate atoms should yield three separate numeric packs.
declare i32 @__VERIFIER_nondet_int()

define void @__VERIFIER_assert(i32 %condition) {
entry:
  ret void
}

define i32 @main() {
entry:
  %a = call i32 @__VERIFIER_nondet_int()
  %b = call i32 @__VERIFIER_nondet_int()
  %c = call i32 @__VERIFIER_nondet_int()
  %d = call i32 @__VERIFIER_nondet_int()
  %e = call i32 @__VERIFIER_nondet_int()
  %f = call i32 @__VERIFIER_nondet_int()
  %keepb = icmp eq i32 %b, 0
  %keepd = icmp eq i32 %d, 0
  %keepf = icmp eq i32 %f, 0
  %ab = icmp slt i32 %a, %b
  %cd = icmp slt i32 %c, %d
  %ef = icmp slt i32 %e, %f
  %both = and i1 %ab, %cd
  %either = or i1 %both, %ef
  %negated = xor i1 %either, true
  %wide = zext i1 %negated to i32
  call void @__VERIFIER_assert(i32 %wide)
  ret i32 0
}
