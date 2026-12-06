; The error call is reachable at u = 0x7fffffff: y = 0x80000000.
; The source arithmetic is unsigned, and the comparison is signed.
; Expected query verdict: May in Box and every relational arm.
target datalayout = "e-m:e-p:32:32-i64:64-n8:16:32-S128"
target triple = "i386-unknown-linux-gnu"

declare i32 @__VERIFIER_nondet_uint()
declare void @__VERIFIER_error()

define i32 @main() {
entry:
  %u = call i32 @__VERIFIER_nondet_uint()
  %y = add i32 %u, 1
  %smaller = icmp slt i32 %y, %u
  br i1 %smaller, label %error, label %done

error:
  call void @__VERIFIER_error()
  br label %done

done:
  ret i32 0
}
