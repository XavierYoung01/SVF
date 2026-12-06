; The error is reachable on little-endian targets: the first byte of 256 is zero.
target datalayout = "e-m:e-p:32:32-i64:64-n8:16:32-S128"
target triple = "i386-unknown-linux-gnu"

%union.word = type { i32 }

declare void @reach_error()

define i32 @main() {
entry:
  %cell = alloca %union.word, align 4
  store volatile i32 256, ptr %cell, align 4
  %byte = load volatile i8, ptr %cell, align 1
  %is_zero = icmp eq i8 %byte, 0
  br i1 %is_zero, label %error, label %done

error:
  call void @reach_error()
  br label %done

done:
  ret i32 0
}
