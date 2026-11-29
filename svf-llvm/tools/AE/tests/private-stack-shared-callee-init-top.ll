; A third caller reaches allocate before %slot has been initialized. The
; context-insensitive callee merges that uninitialized alternative with a
; later initialized one. The current caller's private %slot is unchanged.
declare noalias ptr @malloc(i64)
declare i32 @nondet_i32()
declare void @svf_assert(i1)

define internal ptr @allocate() {
entry:
  %result = call ptr @malloc(i64 8)
  ret ptr %result
}

define internal ptr @other_caller() {
entry:
  %result = call ptr @allocate()
  ret ptr %result
}

define i32 @main() {
entry:
  %slot = alloca ptr, align 8
  %outside = call ptr @other_caller()
  %input = call i32 @nondet_i32()
  %wide = zext i32 %input to i64
  %unknown = inttoptr i64 %wide to ptr
  store ptr %unknown, ptr %slot, align 8
  %first = call ptr @allocate()
  store ptr %first, ptr %slot, align 8
  %second = call ptr @allocate()
  %kept = load ptr, ptr %slot, align 8
  %known = icmp eq ptr %kept, %first
  call void @svf_assert(i1 %known)
  ret i32 0
}
