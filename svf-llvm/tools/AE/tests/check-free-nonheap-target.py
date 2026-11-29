#!/usr/bin/env python3
"""Check modeled frees and recursive summaries across allocation classes.

Usage: check-free-nonheap-target.py /path/to/ae /path/to/extapi.bc
"""

import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


SOURCES = ("free-nonheap-target.ll", "recursive-heap-free.ll")
EXPECTED = ["Safe", "Safe", "Safe", "Safe", "May"]


def main():
    if len(sys.argv) != 3:
        raise SystemExit(f"usage: {sys.argv[0]} /path/to/ae /path/to/extapi.bc")
    ae, extapi = (str(Path(arg).resolve()) for arg in sys.argv[1:])
    env = {key: value for key, value in os.environ.items()
           if not key.startswith("SVF_AE_")}
    env.update(SVF_AE_MAIN_ENV="standard-c", SVF_AE_QUERY_RECHECK="auto")

    for source_name in SOURCES:
        source = Path(__file__).with_name(source_name)
        input_id = hashlib.sha256(source.read_bytes()).hexdigest()
        modes = (("box", "whole"), ("octagon", "closure-pack"))
        if source_name == "recursive-heap-free.ll":
            # Current Octagon call handling marks the code after this
            # recursive summary unreachable, so it cannot test lifetime.
            modes = (("box", "whole"),)
        for domain, policy in modes:
            with tempfile.TemporaryDirectory(prefix="ae-lifetime-") as folder:
                command = [
                    ae, "-ae-relational-calls=through", "-ae-fun-entry=main",
                    "-handle-recur=top", "-model-consts=true", "-model-arrays=true",
                    "-pre-field-sensitive=false", "-stat=false", "-overflow=true",
                    "-null-deref=true", "-ae-query-ledger=queries.tsv",
                    "-ae-closure-differences=false", "-ae-sv-comp=false",
                    "-ae-sparsity=sparse", "-ae-verify-query-coverage",
                    f"-ae-domain={domain}", f"-ae-relational-policy={policy}",
                    f"-extapi={extapi}", f"-ae-query-input-id={input_id}",
                    "-ae-post-check=post.tsv", str(source),
                ]
                subprocess.run(command, cwd=folder, env=env, timeout=90,
                               check=True, stdout=subprocess.DEVNULL)
                with (Path(folder) / "queries.tsv").open(newline="") as stream:
                    rows = [row for row in csv.DictReader(stream, delimiter="\t")
                            if row["function"] == "main" and
                            row["query_kind"] == "load-address"]
                rows.sort(key=lambda row: int(re.search(r":inst=(\d+)",
                                                        row["semantic_site"]).group(1)))
                actual = [row["outcome"] for row in rows]
                if actual != EXPECTED:
                    raise AssertionError(f"{source_name}/{domain}: expected {EXPECTED}, got {actual}")
                print(f"{source_name}/{domain}: {actual}")


if __name__ == "__main__":
    main()
