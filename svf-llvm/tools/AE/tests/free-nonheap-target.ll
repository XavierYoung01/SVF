; Regression for the analyzer's modeled free effect on a finite non-heap target.
; The two invalid free calls deliberately pass stack and global addresses.
; Expected main load-address outcomes in instruction order:
;   stack field before free: Safe
;   stack field after free:  Safe
;   global field before free: Safe
;   global field after free:  May (conservative invalid-free model)
;   heap object after free:  May
; This does not claim that invalid free is defined C behavior.
target datalayout = "e-m:e-p:32:32-i64:64-f80:32-n8:16:32-S128"
target triple = "i386-unknown-linux-gnu"

@global = global { i32, i32 } { i32 0, i32 7 }

declare ptr @malloc(i32)
declare void @free(ptr)

define i32 @main() {
entry:
  %stack = alloca { i32, i32 }, align 4
  %stack.field = getelementptr { i32, i32 }, ptr %stack, i32 0, i32 1
  store i32 7, ptr %stack.field
  %stack.before = load volatile i32, ptr %stack.field
  call void @free(ptr %stack)
  %stack.after = load volatile i32, ptr %stack.field

  %global.field = getelementptr { i32, i32 }, ptr @global, i32 0, i32 1
  %global.before = load volatile i32, ptr %global.field
  call void @free(ptr @global)
  %global.after = load volatile i32, ptr %global.field

  %heap = call ptr @malloc(i32 4)
  store i32 9, ptr %heap
  call void @free(ptr %heap)
  %heap.after = load volatile i32, ptr %heap
  ret i32 0
}
