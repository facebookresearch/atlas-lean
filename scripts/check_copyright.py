#!/usr/bin/env python3
"""Check that Lean files start with a copyright header.

    scripts/check_copyright.py --all              every tracked Lean file but autoform/'s (CI, via check.sh preflight)
    scripts/check_copyright.py --base <git-ref>   files added or modified since <ref>
    scripts/check_copyright.py [--fix] FILE...    the given files

A file passes if it starts with the standard Meta header (exactly) or with a block comment that
names another copyright holder and a license, as kept on code copied from another project such as
Formal Conjectures (Apache 2.0). `--fix` prepends the Meta header to files that have neither.
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

META = """/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
"""
LEADING_BLOCK = re.compile(r"/-(?![-!]).*?-/", re.S)


def problem(text: str) -> str | None:
    if text.startswith(META):
        return None
    block = LEADING_BLOCK.match(text)
    if block is None:
        return "missing copyright header"
    if "Meta Platforms" in block.group(0):
        return "Meta copyright header differs from the standard text"
    if "Copyright" in block.group(0) and re.search(r"[Ll]icen[cs]e", block.group(0)):
        return None
    return "leading comment is not a copyright header"


# AutoformBot's Lean files, under autoform/, are data of the engine rather than ATLAS's library: its probe templates,
# which it fills and runs and whose leading imports it reads back, and its tests' fixture projects, whose bytes the
# tests pin (source digests, golden reports). A header would hide the probes' imports from the engine and break the
# pinned bytes, so they carry none; docs/contributing/code-style.md states the exception.
NOT_ATLAS = (":(exclude)autoform/",)


def tracked_files() -> list[str]:
    out = subprocess.run(["git", "ls-files", "-z", "--", "*.lean", *NOT_ATLAS], check=True, capture_output=True).stdout
    return [f for f in out.decode().split("\0") if f]


def changed_files(base: str) -> list[str]:
    out = subprocess.run(["git", "diff", "--name-only", "--diff-filter=AMR", f"{base}...HEAD", "--", "*.lean",
                          *NOT_ATLAS],
                         check=True, capture_output=True, text=True).stdout
    return [f for f in out.splitlines() if f and Path(f).is_file()]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--all", action="store_true", help="check every tracked .lean file")
    ap.add_argument("--base", help="check .lean files added or modified since this git ref")
    ap.add_argument("--fix", action="store_true", help="prepend the Meta header to files without any header")
    ap.add_argument("files", nargs="*")
    a = ap.parse_args()
    files = tracked_files() if a.all else changed_files(a.base) if a.base else a.files
    failures = 0
    for f in files:
        text = Path(f).read_text(encoding="utf-8")
        why = problem(text)
        if why == "missing copyright header" and a.fix:
            Path(f).write_text(META + "\n" + text.lstrip("\n"), encoding="utf-8")
            continue
        if why:
            print(f"FAIL [copyright]: {f}: {why}", file=sys.stderr)
            failures += 1
    if not failures:
        print(f"ok [copyright]: {len(files)} file(s) checked.")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
