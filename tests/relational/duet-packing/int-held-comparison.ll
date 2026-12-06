; int c = a < b; if (c) __VERIFIER_assert(c);
source_filename = "int-held-comparison.c"
declare i32 @__VERIFIER_nondet_int()
declare void @__VERIFIER_assert(i32)
define i32 @main() !dbg !4 {
entry:
  %a = call i32 @__VERIFIER_nondet_int(), !dbg !8
  %b = call i32 @__VERIFIER_nondet_int(), !dbg !8
  %keepb = icmp eq i32 %b, 0
  %lt = icmp slt i32 %a, %b, !dbg !8
  %c = zext i1 %lt to i32, !dbg !8
  #dbg_value(i32 %c, !7, !DIExpression(), !8)
  %test = icmp ne i32 %c, 0, !dbg !9
  br i1 %test, label %check, label %done, !dbg !9
check:
  call void @__VERIFIER_assert(i32 %c), !dbg !9
  br label %done, !dbg !9
done:
  ret i32 0, !dbg !9
}
!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3}
!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "fixture", isOptimized: true, emissionKind: FullDebug)
!1 = !DIFile(filename: "int-held-comparison.c", directory: ".")
!2 = !{i32 2, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 1, type: !5, scopeLine: 1, spFlags: DISPFlagDefinition, unit: !0)
!5 = !DISubroutineType(types: !10)
!6 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!7 = !DILocalVariable(name: "c", scope: !4, file: !1, line: 2, type: !6)
!8 = !DILocation(line: 2, column: 5, scope: !4)
!9 = !DILocation(line: 3, column: 5, scope: !4)
!10 = !{!6}
