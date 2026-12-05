#!/usr/bin/env python3
"""Compile the paper examples with source provenance and check native packs."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


def pack_names(fields):
    return frozenset(field.rsplit("#", 1)[0] for field in fields)


def check(ae, clang, extapi, work, source, policy, expected, expected_queries=()):
    input_file = work / f"{source}.bc"
    subprocess.run([clang, "-g", "-O0", "-S", "-emit-llvm", str(HERE / f"{source}.c"),
                    "-o", str(input_file)], check=True)
    run = subprocess.run([ae, "-stat=false", "-ae-sparsity=sparse", "-ae-relational",
                          f"-ae-relational-packing={policy}", "-ae-dump-packs",
                          "-ae-relational-post", f"-extapi={extapi}", str(input_file)],
                         capture_output=True, text=True)
    (work / f"{source}.out").write_text(run.stdout)
    (work / f"{source}.err").write_text(run.stderr)
    if run.returncode:
        raise RuntimeError(f"{source} exited {run.returncode}\n{run.stderr}\n{run.stdout}")
    packs = set()
    queries = []
    for line in run.stdout.splitlines():
        if line.startswith("AE_RELATIONAL_SOURCE_PACK "):
            packs.add(pack_names(line.split(": ", 1)[1].split()))
        if line.startswith("AE_IMPACT_QUERY "):
            _, _, finite, *names = line.split()
            queries.append((finite, pack_names(names)))
    assert packs == {frozenset(pack) for pack in expected}, (source, packs)
    assert queries == [(kind, frozenset(pack)) for kind, pack in expected_queries], (source, queries)
    assert re.search(r"^AE_RELATIONAL_POST .*\bfailed=0\b", run.stdout, re.M), (source, run.stdout)
    print(f"PASS {source}")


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
        check(args.ae, args.clang, args.extapi, work, "duet-short-circuit", "duet",
              [("main::a", "main::b", "main::c", "main::d"), ("global",)])
        abi = ("main::a", "main::b", "main::i")
        check(args.ae, args.clang, args.extapi, work, "impact-a-b-i", "impact",
              [abi, ("main::c",)], [("F", abi), ("Top", ())])
        ab = ("main::a", "main::b")
        bc = ("main::b", "main::c")
        check(args.ae, args.clang, args.extapi, work, "impact-overlap", "impact",
              [ab, bc], [("F", ab), ("F", bc)])


if __name__ == "__main__":
    main()
