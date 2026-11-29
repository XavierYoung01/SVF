; The first call carries an unknown value in %slot into a shared callee.
; Before the second call, %slot is strongly set to the allocated object.
; The callee never receives or writes %slot, so that value must survive.
declare noalias ptr @malloc(i64)
declare i32 @nondet_i32()
declare void @svf_assert(i1)

define internal ptr @allocate() {
entry:
  %result = call ptr @malloc(i64 8)
  ret ptr %result
}

define i32 @main() {
entry:
  %slot = alloca ptr, align 8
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
