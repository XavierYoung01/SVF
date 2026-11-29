; A skipped recursive body may free a heap allocation, while the caller's
; stack allocation remains live. main passes depth 0, so the
; concrete execution performs one valid free and does not recurse.
; Expected main load-address outcomes in instruction order:
;   stack field before call:  Safe
;   heap before call:         Safe
;   stack field after call:   Safe
;   global field after call:  May (recursive lifetime TOP retained)
;   heap after call:          May
target datalayout = "e-m:e-p:32:32-i64:64-f80:32-n8:16:32-S128"
target triple = "i386-unknown-linux-gnu"

@global = global { i32, i32 } { i32 0, i32 7 }

declare ptr @malloc(i32)
declare void @free(ptr)

define void @maybe_free_rec(ptr %allocation, i32 %depth) {
entry:
  call void @free(ptr %allocation)
  %more = icmp sgt i32 %depth, 0
  br i1 %more, label %again, label %done
again:
  %next = sub i32 %depth, 1
  call void @maybe_free_rec(ptr %allocation, i32 %next)
  br label %done
done:
  ret void
}

define i32 @main() {
entry:
  %stack = alloca { i32, i32 }, align 4
  %stack.field = getelementptr { i32, i32 }, ptr %stack, i32 0, i32 1
  store i32 7, ptr %stack.field
  %stack.before = load volatile i32, ptr %stack.field
  %heap = call ptr @malloc(i32 4)
  store i32 9, ptr %heap
  %heap.before = load volatile i32, ptr %heap
  call void @maybe_free_rec(ptr %heap, i32 0)
  %stack.after = load volatile i32, ptr %stack.field
  %global.field = getelementptr { i32, i32 }, ptr @global, i32 0, i32 1
  %global.after = load volatile i32, ptr %global.field
  %heap.after = load volatile i32, ptr %heap
  ret i32 0
}
