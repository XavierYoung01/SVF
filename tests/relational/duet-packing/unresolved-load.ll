; The address comes from an unknown integer and has no resolved object.
declare i64 @unknown_address()
declare i32 @__VERIFIER_nondet_int()
declare void @__VERIFIER_assert(i32)
define i32 @main() {
entry:
  %local = call i32 @__VERIFIER_nondet_int()
  %address = call i64 @unknown_address()
  %ptr = inttoptr i64 %address to ptr
  %read = load volatile i32, ptr %ptr
  %keepread = icmp eq i32 %read, 0
  %cmp = icmp slt i32 %local, %read
  %arg = zext i1 %cmp to i32
  call void @__VERIFIER_assert(i32 %arg)
  ret i32 0
}
