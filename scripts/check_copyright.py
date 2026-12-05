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
other tracked file missing from the working tree fails. `--all` reads and fixes files only as
regular files reached without following a symlink, and `--all --fix` writes only a file with no
other hard link that is still the one it read. The file and --base modes read paths as given.
"""
import argparse
import errno
import io
import os
import stat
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


# How --all reads the index and its blobs: with no replacement objects, no hooks and no fsmonitor,
# and with every transport refused. protocol.allow=never alone can be overridden by
# protocol.<name>.allow; each call also runs with GIT_ALLOW_PROTOCOL set to an empty list, which
# overrides both that configuration and any inherited value, and with GIT_NO_LAZY_FETCH=1 for a Git
# that honours it (git_env). Other inherited Git configuration, such as GIT_CONFIG_COUNT entries,
# is passed through as before. Listing the index reads no
# object in an ordinary checkout, so it adds --no-lazy-fetch only if Git knows it; expanding a
# sparse index without it can then only fail. Reading blobs always passes --no-lazy-fetch: a Git
# without it fails those reads, and their files fail.
GIT = ["git", "--no-replace-objects", "-c", "core.fsmonitor=false", "-c", "core.hooksPath=/dev/null",
       "-c", "protocol.allow=never"]
_reader: list[str] = []


def git_env() -> dict[str, str]:
    """The environment for --all's Git calls: a copy of this one, with no transport and no lazy fetch."""
    return dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1")


def git_reader() -> list[str]:
    """GIT, with --no-lazy-fetch if this Git knows it (a local probe that runs no command)."""
    if not _reader:
        probe = subprocess.run(["git", "--no-lazy-fetch", "version"], capture_output=True, env=git_env())
        _reader.extend(GIT[:1] + ["--no-lazy-fetch"] + GIT[1:] if probe.returncode == 0 else GIT)
    return _reader


REGULAR_MODES = ("100644", "100755")
OBJECT_ID = re.compile(r"[0-9a-f]{40}(?:[0-9a-f]{24})?")


def fail_hard(message: str) -> None:
    raise SystemExit(f"FAIL [copyright]: {message}")


def tracked_entries() -> dict[str, list[list[str]]]:
    """The index entries of every tracked Lean file, as [tag, mode, object id, stage] by path."""
    done = subprocess.run(git_reader() + ["ls-files", "-z", "-s", "-t", "--", "*.lean"], capture_output=True,
                          env=git_env())
    if done.returncode:
        fail_hard(f"git ls-files failed: {done.stderr.decode(errors='replace').strip()}")
    entries: dict[str, list[list[str]]] = {}
    for record in done.stdout.split(b"\0"):
        if not record:
            continue
        meta, tab, raw_path = record.partition(b"\t")
        try:
            fields = meta.decode("ascii").split(" ")
        except UnicodeDecodeError:
            fields = []
        if not tab or not raw_path or len(fields) != 4 or len(fields[0]) != 1:
            fail_hard(f"unexpected git ls-files output: {record!r}")
        # Paths are bytes; os.fsdecode keeps any that are not UTF-8 reversible for os.open.
        entries.setdefault(os.fsdecode(raw_path), []).append(fields)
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


def decode(data: bytes) -> str:
    """Text as Path.read_text(encoding="utf-8") gives it: UTF-8, universal newlines."""
    return io.TextIOWrapper(io.BytesIO(data), encoding="utf-8").read()


def open_in_tree(path: str, flags: int) -> int:
    """Open a path below the current directory without following a symlink at any level."""
    parts = PurePosixPath(path).parts
    if not parts or path.startswith("/") or "\\" in path or ".." in parts:
        raise ValueError(path)
    directory = os.open(".", os.O_RDONLY | os.O_DIRECTORY)
    try:
        for part in parts[:-1]:
            child = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=directory)
            os.close(directory)
            directory = child
        return os.open(parts[-1], flags | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)
    finally:
        os.close(directory)


def in_tree_error(error: Exception) -> str:
    if isinstance(error, ValueError):
        return "has an unsafe path"
    if isinstance(error, OSError) and error.errno in (errno.ELOOP, errno.ENOTDIR):
        return "is reached through a symlink or a non-directory in the working tree"
    return f"cannot be read ({type(error).__name__})"


def read_in_tree(path: str) -> tuple[str | None, str | None, tuple[int, int] | None]:
    """(text, None, file identity), or (None, why it cannot be checked, None).

    FileNotFoundError means it is absent."""
    try:
        fd = open_in_tree(path, os.O_RDONLY)
    except FileNotFoundError:
        raise
    except (OSError, ValueError) as error:
        return None, in_tree_error(error), None
    info = os.fstat(fd)
    if not stat.S_ISREG(info.st_mode):
        os.close(fd)
        return None, "is not a regular file in the working tree", None
    with os.fdopen(fd, "rb") as handle:
        try:
            return decode(handle.read()), None, (info.st_dev, info.st_ino)
        except (OSError, UnicodeDecodeError) as error:
            return None, f"cannot be read ({type(error).__name__})", None


def write_in_tree(path: str, text: str, identity: tuple[int, int]) -> str | None:
    """Replace the content of the file that was read, if it is still that one, a regular file with
    no other hard link, reached without following a symlink. Why it was not written, or None."""
    try:
        fd = open_in_tree(path, os.O_WRONLY)
    except (OSError, ValueError) as error:
        return "not fixed: " + in_tree_error(error)
    info = os.fstat(fd)
    why = ("is not a regular file in the working tree" if not stat.S_ISREG(info.st_mode)
           else "has other hard links" if info.st_nlink != 1
           else "changed since it was read" if (info.st_dev, info.st_ino) != identity else None)
    if why:
        os.close(fd)
        return "not fixed: " + why
    with os.fdopen(fd, "wb") as handle:
        handle.truncate(0)
        handle.write(text.encode("utf-8"))
    return None


def read_blobs(oids: list[str]) -> dict[str, bytes | None]:
    """The content of each blob, or None when it is missing or not a blob. No object is fetched."""
    if not oids:
        return {}
    done = subprocess.run(GIT[:1] + ["--no-lazy-fetch"] + GIT[1:] + ["cat-file", "--batch"],
                          input="".join(oid + "\n" for oid in oids).encode(), capture_output=True,
                          env=git_env())
    if done.returncode:
        return dict.fromkeys(oids)
    data, pos, blobs = done.stdout, 0, {}
    for oid in oids:
        end = data.find(b"\n", pos)
        if end < 0:
            fail_hard("unexpected git cat-file output")
        header = data[pos:end].decode(errors="replace").split(" ")
        pos = end + 1
        if header == [oid, "missing"]:
            blobs[oid] = None
        elif len(header) == 3 and header[0] == oid and header[2].isdigit():
            size = int(header[2])
            if data[pos + size:pos + size + 1] != b"\n":
                fail_hard("unexpected git cat-file output")
            blobs[oid] = data[pos:pos + size] if header[1] == "blob" else None
            pos += size + 1
        else:
            fail_hard("unexpected git cat-file output")
    if pos != len(data):
        fail_hard("unexpected git cat-file output")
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
        if a.all:
            try:
                text, why, identity = read_in_tree(f)
            except FileNotFoundError:
                why = index_problem(f, entries[f])
                if why is None:
                    indexed[f] = entries[f][0][2]
                    continue
            else:
                if why is None:
                    why = problem(text)
                    if why == "missing copyright header" and a.fix:
                        fixed = write_in_tree(f, META + "\n" + text.lstrip("\n"), identity)
                        if fixed is None:
                            continue
                        why = f"{why}; {fixed}"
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
    read, unreadable = 0, 0
    for f, oid in indexed.items():
        # --fix never writes a file the sparse checkout leaves out.
        data = blobs.get(oid)
        try:
            text = None if data is None else decode(data)
        except UnicodeDecodeError:
            text = None
        if text is None:
            unreadable += 1
            print(f"FAIL [copyright]: {f}: skip-worktree file absent from the working tree; "
                  "its index entry could not be read as UTF-8 text", file=sys.stderr)
            failures += 1
            continue
        read += 1
        why = problem(text)
        if why:
            print(f"FAIL [copyright]: {f}: {why} (skip-worktree, read from the index)", file=sys.stderr)
            failures += 1
    counts = [f"{read} skip-worktree file(s) read from the index"] if read else []
    counts += [f"{unreadable} could not be read from the index"] if unreadable else []
    note = f" ({', '.join(counts)})" if counts else ""
    if not failures:
        print(f"ok [copyright]: {len(files)} file(s) checked{note}.")
    elif counts:
        print(f"note [copyright]: {len(files)} file(s) listed{note}.", file=sys.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
