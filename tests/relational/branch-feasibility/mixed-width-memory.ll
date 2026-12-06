; Both error calls are reachable on this little-endian target.
; The first reads one byte from %word when %x = 256. The second writes
; the byte 0x80 to a zeroed word, then reads 128 instead of -128.
target datalayout = "e-m:e-p:32:32-i64:64-n8:16:32-S128"
target triple = "i386-unknown-linux-gnu"

declare i32 @__VERIFIER_nondet_int()
declare void @__VERIFIER_error()

define i32 @main() {
entry:
  %word = alloca i32, align 4
  %mixed = alloca i32, align 4
  %raw = call i32 @__VERIFIER_nondet_int()
  %select = call i32 @__VERIFIER_nondet_int()
  %choose = icmp eq i32 %select, 0
  br i1 %choose, label %narrow.load, label %narrow.store

narrow.load:
  %x = and i32 %raw, 511
  store volatile i32 %x, ptr %word, align 4
  %byte = load volatile i8, ptr %word, align 1
  %extended = sext i8 %byte to i32
  %different = icmp ne i32 %extended, %x
  br i1 %different, label %load.error, label %done

load.error:
  call void @__VERIFIER_error()
  br label %done

narrow.store:
  %input = trunc i32 %raw to i8
  store volatile i32 0, ptr %mixed, align 4
  store volatile i8 %input, ptr %mixed, align 1
  %full = load volatile i32, ptr %mixed, align 4
  %signed = sext i8 %input to i32
  %mismatch = icmp ne i32 %full, %signed
  br i1 %mismatch, label %store.error, label %done

store.error:
  call void @__VERIFIER_error()
  br label %done

done:
  ret i32 0
}
