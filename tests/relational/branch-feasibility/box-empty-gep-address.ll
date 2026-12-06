; The partial write cannot define the bits of a pointer. A second GEP
; through the first one still has an unknown base and must stay May.
target datalayout = "e-p:64:64-i64:64-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %slot = alloca ptr, align 8
  store i32 0, ptr %slot, align 4
  %unknown = load ptr, ptr %slot, align 8
  %first = getelementptr i8, ptr %unknown, i64 1
  %second = getelementptr i8, ptr %first, i64 1
  ret i32 0
}
