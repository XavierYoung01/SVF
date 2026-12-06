; __VERIFIER_assert(local < global);
@global = global i32 5
declare i32 @__VERIFIER_nondet_int()
declare void @__VERIFIER_assert(i32)
define i32 @main() {
entry:
  %local = call i32 @__VERIFIER_nondet_int()
  %shared = load volatile i32, ptr @global
  %keepshared = icmp eq i32 %shared, 0
  %cmp = icmp slt i32 %local, %shared
  %arg = zext i1 %cmp to i32
  call void @__VERIFIER_assert(i32 %arg)
  ret i32 0
}
