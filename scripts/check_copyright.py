#!/usr/bin/env python3
"""Check that Lean files start with a copyright header.

    scripts/check_copyright.py --all              every tracked Lean file (CI, via check.sh preflight)
    scripts/check_copyright.py --base <git-ref>   files added or modified since <ref>
    scripts/check_copyright.py [--fix] FILE...    the given files

A file passes if it starts with the standard Meta header (exactly) or with a block comment that
names another copyright holder and a license, as kept on code copied from another project such as
Formal Conjectures (Apache 2.0). `--fix` prepends the Meta header to files that have neither.

In a sparse checkout, `--all` reads a skip-worktree file that is absent from the working tree from
the index (a stage-0 regular file only), says how many it read that way, and never writes it. Any
other tracked file missing from the working tree fails.
"""
import argparse
import os
import re
import subprocess
import sys
from pathlib import Path, PurePosixPath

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


# Local reads only: no hooks, no fsmonitor, no transport, no lazy fetch of missing objects.
GIT = ["git", "-c", "core.fsmonitor=false", "-c", "core.hooksPath=/dev/null", "-c", "protocol.allow=never"]
REGULAR_MODES = ("100644", "100755")
OBJECT_ID = re.compile(r"[0-9a-f]{40}(?:[0-9a-f]{24})?")


def fail_hard(message: str) -> None:
    raise SystemExit(f"FAIL [copyright]: {message}")


def tracked_entries() -> dict[str, list[list[str]]]:
    """The index entries of every tracked Lean file, as [tag, mode, object id, stage] by path."""
    done = subprocess.run(GIT + ["ls-files", "-z", "-s", "-t", "--", "*.lean"], capture_output=True)
    if done.returncode:
        fail_hard(f"git ls-files failed: {done.stderr.decode(errors='replace').strip()}")
    entries: dict[str, list[list[str]]] = {}
    for record in done.stdout.decode().split("\0"):
        if not record:
            continue
        meta, tab, path = record.partition("\t")
        fields = meta.split(" ")
        if not tab or not path or len(fields) != 4 or len(fields[0]) != 1:
            fail_hard(f"unexpected git ls-files output: {record!r}")
        entries.setdefault(path, []).append(fields)
    return entries


def index_problem(path: str, entries: list[list[str]]) -> str | None:
    """Why the index copy of a tracked file absent from the working tree cannot stand in for it."""
    if not any(tag == "S" for tag, *_ in entries):
        return "tracked file is missing from the working tree"
    if len(entries) != 1 or entries[0][3] != "0":
        return "skip-worktree entry is unmerged"
    _, mode, oid, _ = entries[0]
    if mode not in REGULAR_MODES:
        return f"skip-worktree entry is not a regular file (mode {mode})"
    if not OBJECT_ID.fullmatch(oid):
        return "skip-worktree entry has a malformed object id"
    parts = PurePosixPath(path).parts
    if path.startswith("/") or "\\" in path or ".." in parts:
        return "skip-worktree entry has an unsafe path"
    return None


def read_blobs(oids: list[str]) -> dict[str, bytes | None]:
    """The content of each blob, or None when it is missing or not a blob. No object is fetched."""
    if not oids:
        return {}
    done = subprocess.run(["git", "--no-lazy-fetch", "--no-replace-objects", *GIT[1:], "cat-file", "--batch"],
                          input="".join(oid + "\n" for oid in oids).encode(), capture_output=True)
    if done.returncode:
        return dict.fromkeys(oids)
    data, pos, blobs = done.stdout, 0, {}
    for oid in oids:
        end = data.find(b"\n", pos)
        if end < 0:
            fail_hard("unexpected git cat-file output")
        header = data[pos:end].decode(errors="replace").split(" ")
        pos = end + 1
        if len(header) == 3 and header[2].isdigit():
            size = int(header[2])
            if data[pos + size:pos + size + 1] != b"\n":
                fail_hard("unexpected git cat-file output")
            blobs[oid] = data[pos:pos + size] if header[:2] == [oid, "blob"] else None
            pos += size + 1
        else:
            blobs[oid] = None
    return blobs


def changed_files(base: str) -> list[str]:
    out = subprocess.run(["git", "diff", "--name-only", "--diff-filter=AMR", f"{base}...HEAD", "--", "*.lean"],
                         check=True, capture_output=True, text=True).stdout
    return [f for f in out.splitlines() if f and Path(f).is_file()]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--all", action="store_true", help="check every tracked .lean file")
    ap.add_argument("--base", help="check .lean files added or modified since this git ref")
    ap.add_argument("--fix", action="store_true", help="prepend the Meta header to files without any header")
    ap.add_argument("files", nargs="*")
    a = ap.parse_args()
    entries = tracked_entries() if a.all else {}
    files = list(entries) if a.all else changed_files(a.base) if a.base else a.files
    failures = 0
    indexed: dict[str, str] = {}  # skip-worktree files absent from the working tree: path -> blob id
    for f in files:
        if a.all and not os.path.lexists(f):
            why = index_problem(f, entries[f])
            if why is None:
                indexed[f] = entries[f][0][2]
                continue
        else:
            try:
                text = Path(f).read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as error:
                why = f"cannot be read ({type(error).__name__})"
            else:
                why = problem(text)
                if why == "missing copyright header" and a.fix:
                    Path(f).write_text(META + "\n" + text.lstrip("\n"), encoding="utf-8")
                    continue
        if why:
            print(f"FAIL [copyright]: {f}: {why}", file=sys.stderr)
            failures += 1
    blobs = read_blobs(sorted(set(indexed.values())))
    for f, oid in indexed.items():
        data = blobs.get(oid)
        try:
            why = "cannot be read from the index" if data is None else problem(data.decode("utf-8"))
        except UnicodeDecodeError:
            why = "cannot be read from the index (UnicodeDecodeError)"
        if why:
            # --fix never writes a file the sparse checkout leaves out.
            print(f"FAIL [copyright]: {f}: {why} (skip-worktree, read from the index)", file=sys.stderr)
            failures += 1
    note = f" ({len(indexed)} skip-worktree file(s) read from the index)" if indexed else ""
    if not failures:
        print(f"ok [copyright]: {len(files)} file(s) checked{note}.")
    elif indexed:
        print(f"note [copyright]: {len(files)} file(s) checked{note}.", file=sys.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
