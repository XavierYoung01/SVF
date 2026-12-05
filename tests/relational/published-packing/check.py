#!/usr/bin/env python3
"""Compile the paper examples with source provenance and check native packs."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


def pack_names(fields):
    return frozenset(field.rsplit("#", 1)[0] for field in fields)


def run_input(ae, clang, extapi, work, source, policy, options=(), passes="", fragments=0,
              without_location=None, without_source=False, archived_source=False):
    label = f"{source}-{passes}" if passes else source
    if fragments:
        label += f"-fragments{fragments}"
    if without_location:
        label += "-without-location"
    if without_source:
        label += "-without-source"
    if archived_source:
        label += "-archived-source"
    input_file = work / f"{label}.ll"
    subprocess.run([clang, "-g", "-O0", "-Xclang", "-disable-O0-optnone", "-S", "-emit-llvm",
                    str(HERE / f"{source}.c"), "-o", str(input_file)], check=True)
    if passes:
        optimized = work / f"{label}-opt.ll"
        subprocess.run([str(Path(clang).with_name("opt")), "-S", f"-passes={passes}", str(input_file),
                        "-o", str(optimized)], check=True)
        input_file = optimized
    if fragments:
        ir = input_file.read_text()
        variable = re.search(r'^!(\d+) = !DILocalVariable\(name: "b",', ir, re.M)[1]
        if fragments == 1:
            ir, changed = re.subn(rf"(#dbg_value\([^\n]*, !{variable}, )!DIExpression\(\)",
                                  r"\g<1>!DIExpression(DW_OP_LLVM_fragment, 0, 16)", ir)
        else:
            ir, changed = re.subn(
                rf"#dbg_value\(i32 (%\S+), !{variable}, !DIExpression\(\), (!\d+)\)",
                rf"""%b.low = trunc i32 \1 to i16
    %b.shifted = lshr i32 \1, 16
    %b.high = trunc i32 %b.shifted to i16
    #dbg_value(i16 %b.low, !{variable}, !DIExpression(DW_OP_LLVM_fragment, 0, 16), \2)
    #dbg_value(i16 %b.high, !{variable}, !DIExpression(DW_OP_LLVM_fragment, 16, 16), \2)""", ir)
        assert changed, ir
        input_file.write_text(ir)
    if without_source:
        ir = input_file.read_text()
        ir, changed = re.subn(r'(!DIFile\(filename: ")[^"]+', r'\1unavailable-source-fixture.c', ir)
        assert changed, ir
        input_file.write_text(ir)
    env = os.environ.copy()
    if archived_source:
        contents = (HERE / f"{source}.c").read_bytes()
        checksum = hashlib.md5(contents).hexdigest()
        archive = work / "source-archive"
        archive.mkdir(exist_ok=True)
        (archive / checksum).write_bytes(contents)
        env["AE_DUET_SOURCE_DIR"] = str(archive)
        ir, changed = re.subn(
            rf'(!DIFile\(filename: ")[^"]+(".*checksum: "{checksum}")',
            r'\1unavailable-primary-source.c\2', input_file.read_text())
        assert changed, ir
        input_file.write_text(ir)
    if without_location:
        ir = input_file.read_text()
        variable = re.search(rf'^!(\d+) = !DILocalVariable\(name: "{without_location}",', ir, re.M)[1]
        address = re.search(rf"#dbg_declare\(ptr (%[\w.]+), !{variable},", ir)[1]
        ir, changed = re.subn(rf"(store [^\n]+, ptr {re.escape(address)}, align \d+), !dbg !\d+$",
                              r"\1", ir, flags=re.M)
        assert changed, ir
        input_file.write_text(ir)
    run = subprocess.run([ae, "-stat=false", "-ae-sparsity=sparse", "-ae-relational",
                          f"-ae-relational-packing={policy}", "-ae-dump-packs",
                          "-ae-relational-post", f"-extapi={extapi}", *options, str(input_file)],
                         capture_output=True, text=True, env=env)
    (work / f"{label}.out").write_text(run.stdout)
    (work / f"{label}.err").write_text(run.stderr)
    if run.returncode:
        raise RuntimeError(f"{source} exited {run.returncode}\n{run.stderr}\n{run.stdout}")
    assert re.search(r"^AE_RELATIONAL_POST .*\bfailed=0\b", run.stdout, re.M), (source, run.stdout)
    return run.stdout


def check(ae, clang, extapi, work, source, policy, expected, expected_queries=(), **ir_options):
    stdout = run_input(ae, clang, extapi, work, source, policy, **ir_options)
    packs = set()
    queries = []
    for line in stdout.splitlines():
        if line.startswith("AE_RELATIONAL_SOURCE_PACK "):
            packs.add(pack_names(line.split(": ", 1)[1].split()))
        if line.startswith("AE_IMPACT_QUERY "):
            _, _, finite, *names = line.split()
            queries.append((finite, pack_names(names)))
    assert packs == {frozenset(pack) for pack in expected}, (source, packs)
    assert queries == [(kind, frozenset(pack)) for kind, pack in expected_queries], (source, queries)
    suffix = " ".join(f"{name}={value}" for name, value in ir_options.items())
    print(f"PASS {source}{' (' + suffix + ')' if suffix else ''}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--ae", required=True)
    parser.add_argument("--clang", required=True)
    parser.add_argument("--extapi", required=True)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary:
        work = args.out or Path(temporary)
        work.mkdir(parents=True, exist_ok=True)

        check(args.ae, args.clang, args.extapi, work, "duet-producer-consumer", "duet",
              [("counter",), ("producer::batch",), ("main::batch",), ("main::argv",)])
        check(args.ae, args.clang, args.extapi, work, "duet-source-arity", "duet",
              [("main::x", "main::a"), ("main::y",), ("main::z",)])
        check(args.ae, args.clang, args.extapi, work, "duet-source-arity", "duet",
              [("main::x", "main::a"), ("main::y",), ("main::z",)], without_location="a")
        check(args.ae, args.clang, args.extapi, work, "duet-short-circuit", "duet",
              [("main::a", "main::b", "main::c", "main::d"), ("global",)])
        check(args.ae, args.clang, args.extapi, work, "duet-fields", "duet",
              [("main::obj.a", "main::x"), ("main::obj.b", "main::y"), ("main::obj",)])
        check(args.ae, args.clang, args.extapi, work, "duet-disjunction", "duet",
              [("main::x", "main::y", "main::z")])
        check(args.ae, args.clang, args.extapi, work, "duet-disjunction", "duet",
              [("main::x", "main::y", "main::z")], without_source=True)
        check(args.ae, args.clang, args.extapi, work, "duet-remapped-source", "duet",
              [("main::first", "main::n", "main::i"), ("main::second", "main::m", "main::j")],
              passes="mem2reg", archived_source=True)
        abi = ("main::a", "main::b", "main::i")
        check(args.ae, args.clang, args.extapi, work, "impact-a-b-i", "impact",
              [abi, ("main::c",)], [("F", abi), ("Top", ())])
        check(args.ae, args.clang, args.extapi, work, "impact-a-b-i", "impact",
              [abi, ("main::c",)], [("F", abi), ("Top", ())], passes="mem2reg")
        partial = run_input(args.ae, args.clang, args.extapi, work, "impact-a-b-i", "impact",
                            passes="mem2reg", fragments=1)
        assert re.search(r"^AE_PACKING_SOURCE_OMISSION partial_or_computed_debug_value=1$", partial, re.M), partial
        assert re.search(r"^AE_RELATIONAL_SOURCE_PACK \d+: main::b#\d+$", partial, re.M), partial
        print("PASS impact-a-b-i (partial fragment preserves b's identity and havocs its value)")
        check(args.ae, args.clang, args.extapi, work, "impact-a-b-i", "impact",
              [abi, ("main::c",)], [("F", abi), ("Top", ())], passes="mem2reg", fragments=2)
        check(args.ae, args.clang, args.extapi, work, "impact-unsigned", "impact",
              [abi], [("F", abi)], passes="mem2reg")
        check(args.ae, args.clang, args.extapi, work, "impact-havoc", "impact",
              [abi], [("F", abi), ("Top", ()), ("F", abi), ("Top", ())])
        ga = ("g", "main::a")
        gas = (*ga, "main::source")
        check(args.ae, args.clang, args.extapi, work, "impact-external-modset", "impact",
              [ga, gas, ("main::destination",)],
              [("F", ga), ("F", ga), ("F", gas), ("F", gas)] + [("Top", ())] * 4)
        conditional = ("main::b", "main::x", "main::w", "main::y")
        check(args.ae, args.clang, args.extapi, work, "impact-conditional", "impact",
              [conditional, ("main::z",)], [("F", conditional), ("Top", ())], passes="mem2reg,simplifycfg")
        ab = ("main::a", "main::b")
        bc = ("main::b", "main::c")
        check(args.ae, args.clang, args.extapi, work, "impact-overlap", "impact",
              [ab, bc], [("F", ab), ("F", bc)])
        xy = ("main::x", "main::y", "successor::value")
        uv = ("main::u", "main::v", "successor::value")
        check(args.ae, args.clang, args.extapi, work, "impact-calls", "impact",
              [xy, uv], [("F", xy), ("F", uv)])
        inline_xy = ("main::x", "main::y", "main::value1")
        inline_uv = ("main::u", "main::v", "main::value2")
        check(args.ae, args.clang, args.extapi, work, "impact-calls-inlined", "impact",
              [inline_xy, inline_uv], [("F", inline_xy), ("F", inline_uv)])
        stdout = run_input(args.ae, args.clang, args.extapi, work, "impact-heap", "impact",
                           ["-ae-alloc-size", "-overflow=true"])
        sizes = {}
        for node, site, kind in re.findall(r"^AE_IMPACT_ACCESS (\d+) site=(\d+) kind=(\w+)$", stdout, re.M):
            sizes.setdefault((node, kind), set()).add(site)
        assert any(kind == "gep" and len(sites) == 2 for (_, kind), sites in sizes.items()), sizes
        assert any(kind == "count" and len(sites) == 2 for (_, kind), sites in sizes.items()), sizes
        assert any(kind == "string" and len(sites) == 2 for (_, kind), sites in sizes.items()), sizes
        assert len(re.findall(r"^AE_RELATIONAL_SOURCE_PACK .* Size\(o\d+\)", stdout, re.M)) == 2, stdout
        print("PASS impact-heap")
        stdout = run_input(args.ae, args.clang, args.extapi, work, "impact-offset-alternatives", "impact",
                           ["-ae-alloc-size", "-overflow=true"], passes="mem2reg")
        alternatives = {}
        for node, site in re.findall(r"^AE_IMPACT_ACCESS (\d+) site=(\d+) kind=count$", stdout, re.M):
            by_site = alternatives.setdefault(node, {})
            by_site[site] = by_site.get(site, 0) + 1
        assert any(sorted(by_site.values()) == [1, 2] for by_site in alternatives.values()), stdout
        print("PASS impact-offset-alternatives")


if __name__ == "__main__":
    main()
