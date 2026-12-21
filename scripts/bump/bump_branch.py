#!/usr/bin/env python3
"""Keep a Lean/Mathlib bump branch close to main. See docs/infra/version-bumps.md.

    scripts/bump/bump_branch.py status [--main REF] [--json]
        How far the checked-out bump branch is behind main, whether merging main now
        conflicts and where, and how much of the tree the bump touches.

    scripts/bump/bump_branch.py merge-main [--main REF] [--no-commit] [--adjacent]
        Merge main into the checked-out bump branch with a merge commit (never a rebase,
        so the bump commit stays exactly what pinned_bump.py produced). With --adjacent, a
        conflict where one side rewrote one whole doc comment and the other changed the one
        line next to it (a non-blank line with no `/-` or `-/`) is merged too. Other
        conflicts are left for you: resolve them, `git add` them, then `git commit`. Build
        before pushing either way.

    scripts/bump/bump_branch.py breakage LOG [--main REF] [--since REV]
        Read a failed `lake build` log and list each failing module with the main pull
        requests that changed its file since REV (default: the main commits that the
        latest merge of main brought in): candidates for the cause, not proof of it.

REF defaults to origin/main; fetch it first.
"""

from __future__ import annotations

import argparse
import difflib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True

PR_NUMBER = re.compile(r"(?:Merge pull request #(\d+)|\(#(\d+)\)\s*$)")
# `lake build` marks a failed job `✖ [12/345] Building Some.Module (8.0s)`.
FAILED_JOB = re.compile(r"✖ \[\d+/\d+\] (?:Building|Built|Compiling|Running) (\S+)")
ERROR_FILE = re.compile(r"^error: (?:\./)*(\S+?\.lean):\d+:\d+:", re.M)


class Stop(Exception):
    """A condition the user must handle; the message says how."""


# The checkout the command works on: the one the command runs in.
REPO = Path.cwd()


# File names are never read as path patterns (`Notes[1].lean` must not also match `Notes1.lean`).
GIT_ENV = {**os.environ, "GIT_LITERAL_PATHSPECS": "1"}


def git(*args: str, check: bool = True) -> subprocess.CompletedProcess:
    proc = subprocess.run(["git", *args], cwd=REPO, capture_output=True, text=True, env=GIT_ENV)
    if check and proc.returncode != 0:
        raise Stop(f"git {' '.join(args)} failed:\n{proc.stderr.strip()}")
    return proc


def git_bytes(*args: str) -> bytes | None:
    proc = subprocess.run(["git", *args], cwd=REPO, capture_output=True, env=GIT_ENV)
    return proc.stdout if proc.returncode == 0 else None


def rev(ref: str) -> str:
    return git("rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}", check=False).stdout.strip()


def merge_head() -> str:
    return git("rev-parse", "-q", "--verify", "MERGE_HEAD", check=False).stdout.strip()


def pr_numbers(subjects: list[str]) -> list[int]:
    numbers = []
    for subject in subjects:
        match = PR_NUMBER.search(subject)
        if match:
            numbers.append(int(match.group(1) or match.group(2)))
    return numbers


def show(spec: str) -> str | None:
    data = git_bytes("show", spec)
    return None if data is None else data.decode("utf-8")


# ---------------------------------------------------------------- status


def status(main_ref: str) -> dict:
    head, main = rev("HEAD"), rev(main_ref)
    if not main:
        raise Stop(f"{main_ref} is not a commit; run `git fetch origin main` first")
    base = git("merge-base", head, main).stdout.strip()
    subjects = git("log", "--first-parent", "--format=%s", f"{base}..{main}").stdout.splitlines()
    tree = git("merge-tree", "--write-tree", "--name-only", "-z", "--no-messages", head, main, check=False)
    if tree.returncode not in (0, 1):
        raise Stop(f"git merge-tree failed:\n{tree.stderr.strip()}")
    conflicts = [p for p in tree.stdout.split("\0")[1:] if p] if tree.returncode == 1 else []
    changed = [p for p in git("diff", "--name-only", "--no-renames", "-z", base, head).stdout.split("\0") if p]
    return {
        "head": head,
        "main": main,
        "merge_base": base,
        "main_commits_since": len(subjects),
        "main_prs_since": pr_numbers(subjects),
        "main_since": git("log", "-1", "--format=%cI", base).stdout.strip(),
        "conflicts_with_main": conflicts,
        "toolchain": (show(f"{head}:lean-toolchain") or "").strip(),
        "main_toolchain": (show(f"{main}:lean-toolchain") or "").strip(),
        "files_changed": len(changed),
        "lean_files_changed": sum(1 for path in changed if path.endswith(".lean")),
    }


def print_status(report: dict) -> None:
    print(f"bump  {report['head'][:12]}  {report['toolchain']}")
    print(f"main  {report['main'][:12]}  {report['main_toolchain']}")
    print(f"behind main by {report['main_commits_since']} commit(s), "
          f"{len(report['main_prs_since'])} pull request(s), since {report['main_since']}")
    print(f"the bump changes {report['files_changed']} file(s), {report['lean_files_changed']} of them Lean")
    if report["conflicts_with_main"]:
        print(f"merging main now conflicts in {len(report['conflicts_with_main'])} file(s):")
        for path in report["conflicts_with_main"]:
            print(f"  {path}")
    else:
        print("merging main now is clean")


# ---------------------------------------------------------------- conflicts


def unmerged_paths() -> list[str]:
    out = git("diff", "--name-only", "--diff-filter=U", "-z").stdout
    return [path for path in out.split("\0") if path]


# ---------------------------------------------------------------- neighbouring lines


def lines_of(text: str) -> list[str]:
    """`text` split after each LF, as git splits lines; a CR stays part of its line, and no
    other character (form feed, U+2028, ...) ends a line."""
    lines = [line + "\n" for line in text.split("\n")]
    lines[-1] = lines[-1][:-1]
    return lines if lines[-1] else lines[:-1]


def edits(base: list[str], side: list[str]) -> list[tuple[int, int, list[str]]]:
    """The changes from `base` to `side` as (start, end, new lines) over base line ranges."""
    matcher = difflib.SequenceMatcher(None, base, side, autojunk=False)
    return [(i1, i2, side[j1:j2]) for tag, i1, i2, j1, j2 in matcher.get_opcodes() if tag != "equal"]


DOC_OPENERS = ("/--", "/-!")


def is_doc_comment(lines: list[str]) -> bool:
    """Exactly one whole Lean doc comment: it opens on the first line and closes on the last,
    with no other comment delimiter in between."""
    text = "".join(lines).strip()
    return (bool(lines) and text.startswith(DOC_OPENERS) and text.endswith("-/")
            and text.count("/-") == 1 and text.count("-/") == 1)


def is_code_line(lines: list[str]) -> bool:
    """A single non-blank line with no comment delimiter."""
    return len(lines) == 1 and bool(lines[0].strip()) and "/-" not in lines[0] and "-/" not in lines[0]


def merge_adjacent(base: str, ours: str, theirs: str) -> str | None:
    """Three-way merge of one conflict whose two sides only touch: one side rewrote a whole
    doc comment and the other edited the single declaration line next to it, which is how a
    docstring campaign on main meets a bump's `noncomputable`. Neither change can then
    contain any of the other. Every other conflict (overlapping changes, an insertion or
    deletion at the seam, any other pair of neighbouring changes) returns None, for a
    person."""
    b, o, t = (lines_of(text) for text in (base, ours, theirs))
    mine, other = edits(b, o), edits(b, t)
    for s1, e1, new1 in mine:
        for s2, e2, new2 in other:
            if s1 < e2 and s2 < e1:  # both change some of the same lines
                return None
            if s1 == e1 or s2 == e2:  # an insertion: refused at or inside the other change
                if (s1 == e1 and s2 <= s1 <= e2) or (s2 == e2 and s1 <= s2 <= e1):
                    return None
                continue
            if e1 != s2 and e2 != s1:  # apart
                continue
            old1, old2 = b[s1:e1], b[s2:e2]
            doc_then_code = is_doc_comment(old1) and is_doc_comment(new1) and is_code_line(old2) and is_code_line(new2)
            code_then_doc = is_doc_comment(old2) and is_doc_comment(new2) and is_code_line(old1) and is_code_line(new1)
            if not (doc_then_code or code_then_doc):
                return None
    merged, position = [], 0
    for start, end, new in sorted(mine + other, key=lambda change: (change[0], change[1])):
        merged += b[position:start] + new
        position = end
    return "".join(merged + b[position:])


def marker_size(*texts: str) -> int:
    """A conflict-marker width that no line of the inputs can be mistaken for."""
    longest = 0
    for text in texts:
        for char in "<|=>":
            for run in re.findall(r"(?m)^" + re.escape(char) + "+", text):
                longest = max(longest, len(run))
    return max(32, longest + 1)


def merge_conflicts_adjacent(base: str, ours: str, theirs: str) -> str | None:
    """Git's own merge of the file, with each conflict block that only joins changes to
    neighbouring lines merged by `merge_adjacent`; None if any block needs a person, or if the
    result cannot be read back unambiguously."""
    size = marker_size(base, ours, theirs)
    with tempfile.TemporaryDirectory() as tmp:
        names = []
        for name, text in (("ours", ours), ("base", base), ("theirs", theirs)):
            path = Path(tmp) / name
            path.write_bytes(text.encode("utf-8"))
            names.append(str(path))
        proc = subprocess.run(["git", "merge-file", "-p", "--diff3", f"--marker-size={size}",
                               "-L", "ours", "-L", "base", "-L", "theirs", *names], capture_output=True)
    if proc.returncode < 0 or proc.returncode > 127:
        raise Stop(f"git merge-file failed:\n{proc.stderr.decode('utf-8', 'replace').strip()}")
    output = proc.stdout.decode("utf-8")
    if proc.returncode == 0:
        return output
    starts, middle, separator, ends = ("<" * size + " ours", "|" * size + " base", "=" * size,
                                       ">" * size + " theirs")
    out, block, state, blocks = [], {"ours": [], "base": [], "theirs": []}, None, 0
    for line in lines_of(output):
        bare = line.rstrip("\r\n")
        if state is None and bare == starts:
            state = "ours"
        elif state == "ours" and bare == middle:
            state = "base"
        elif state == "base" and bare == separator:
            state = "theirs"
        elif state == "theirs" and bare == ends:
            merged = merge_adjacent(*("".join(block[k]) for k in ("base", "ours", "theirs")))
            if merged is None:
                return None
            out.append(merged)
            blocks += 1
            block, state = {"ours": [], "base": [], "theirs": []}, None
        elif state is None:
            out.append(line)
        else:
            block[state].append(line)
    if state is not None or blocks != proc.returncode:
        return None
    return "".join(out)


def stage_entries(path: str) -> dict[int, str]:
    """The unmerged index entries of `path`: stage number -> mode."""
    entries = {}
    for entry in git("ls-files", "-u", "-z", "--", path).stdout.split("\0"):
        if entry:
            meta = entry.split("\t", 1)[0].split()
            entries[int(meta[2])] = meta[0]
    return entries


def resolve_adjacent(paths: list[str]) -> list[str]:
    """Resolve and stage each conflicted file whose conflicts only join changes to
    neighbouring lines; return the files that still need a person. Only regular files in
    UTF-8, with all three versions ending in a newline, are tried."""
    left = []
    for path in paths:
        texts = None
        if stage_entries(path) == {1: "100644", 2: "100644", 3: "100644"}:
            blobs = [git_bytes("show", f":{stage}:{path}") for stage in (1, 2, 3)]
            try:
                texts = [blob.decode("utf-8") for blob in blobs]
            except (AttributeError, UnicodeDecodeError):
                texts = None
        if texts is None or any(text and not text.endswith("\n") for text in texts):
            left.append(path)
            continue
        merged = merge_conflicts_adjacent(*texts)
        if merged is None:
            left.append(path)
            continue
        (REPO / path).write_bytes(merged.encode("utf-8"))
        git("add", "--", path)
        print(f"{path}: merged changes to neighbouring lines")
    return left


# ---------------------------------------------------------------- merge


def merge_main(main_ref: str, commit: bool, adjacent: bool = False) -> int:
    main = rev(main_ref)
    if not main:
        raise Stop(f"{main_ref} is not a commit; run `git fetch origin main` first")
    if merge_head():
        raise Stop("a merge is already in progress; finish it with `git commit` or abort it")
    if git("status", "--porcelain", "--untracked-files=no").stdout.strip():
        raise Stop("the working tree has uncommitted changes; commit or stash them first")
    if git("merge-base", "--is-ancestor", main, "HEAD", check=False).returncode == 0:
        print(f"{main_ref} is already merged")
        return 0
    proc = git("merge", "--no-ff", "--no-commit", main, check=False)
    if proc.returncode != 0 and not unmerged_paths():
        raise Stop(f"git merge failed:\n{proc.stdout.strip()}\n{proc.stderr.strip()}")
    left = unmerged_paths()
    if adjacent and left:
        left = resolve_adjacent(left)
    if left:
        print("Resolve these, `git add` them, then `git commit`:")
        for path in left:
            print(f"  {path}")
        return 3
    if commit:
        git("commit", "--no-edit")
        print(f"committed {rev('HEAD')[:12]}")
    return 0


# ---------------------------------------------------------------- breakage


def library_module(path: str) -> str:
    """The module of a Lean file, by its path relative to the repository root: a library's sources are under
    library/<name>/, or library/tests/<name>/ for a test library (lakefile.toml's srcDir)."""
    parts = path[:-len(".lean")].split("/")
    if parts[:2] == ["library", "tests"] and len(parts) > 2:
        parts = parts[2:]
    elif parts[:1] == ["library"] and len(parts) > 1:
        parts = parts[1:]
    return ".".join(parts)


def module_path(module: str) -> str:
    """The path of *module*'s file relative to the repository root, under its library's folder (see library_module)."""
    library, *rest = module.split(".")
    folder = f"library/tests/{library}" if library.endswith("Test") else f"library/{library}"
    return "/".join([folder, *rest]) + ".lean"


def failing_modules(log: str) -> list[str]:
    modules = dict.fromkeys(FAILED_JOB.findall(log))
    for path in ERROR_FILE.findall(log):
        modules.setdefault(library_module(path), None)
    return list(modules)


def default_range(main_ref: str) -> str:
    """The main commits the latest merge of main into this branch brought in (or is bringing
    in, during a merge). Only the branch's own merges count, not main's history."""
    pending = merge_head()
    if pending:
        return f"{git('merge-base', 'HEAD', pending).stdout.strip()}..{pending}"
    main = rev(main_ref)
    if not main:
        raise Stop(f"{main_ref} is not a commit; run `git fetch origin main` first")
    log = git("log", "--first-parent", "--merges", "--format=%H %P", f"{main}..HEAD").stdout
    for line in log.splitlines():
        parents = line.split()[1:]
        if len(parents) >= 2 and git("merge-base", "--is-ancestor", parents[1], main, check=False).returncode == 0:
            return f"{git('merge-base', parents[0], parents[1]).stdout.strip()}..{parents[1]}"
    raise Stop("this branch has no merge of main yet; pass --since")


def breakage(log_path: Path, main_ref: str, since: str | None) -> int:
    modules = failing_modules(log_path.read_text(encoding="utf-8", errors="replace"))
    if not modules:
        print("no failing module found in the log")
        return 0
    if since:
        main = rev(main_ref)
        if not main:
            raise Stop(f"{main_ref} is not a commit; run `git fetch origin main` first")
        span = f"{since}..{main}"
    else:
        span = default_range(main_ref)
    start, end = span.split("..")
    print(f"candidate pull requests: main commits {start[:12]}..{end[:12]} that changed each failing module")
    for module in modules:
        path = module_path(module)
        print(module)
        if not (REPO / path).is_file() and git_bytes("cat-file", "-e", f"{end}:{path}") is None:
            print("  not a file of this repository (an upstream module, or a missing import)")
            continue
        lines = git("log", "--first-parent", "--format=%h %s", span, "--", path).stdout.splitlines()
        if not lines:
            print("  not changed on main in that range: a dependency changed, or the bump itself breaks it")
        for line in lines:
            print(f"  {line}")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    p_status = sub.add_parser("status", help="how far the bump branch is behind main")
    p_status.add_argument("--main", default="origin/main")
    p_status.add_argument("--json", action="store_true")
    p_merge = sub.add_parser("merge-main", help="merge main into the bump branch")
    p_merge.add_argument("--main", default="origin/main")
    p_merge.add_argument("--no-commit", action="store_true")
    p_merge.add_argument("--adjacent", action="store_true",
                         help="also merge a conflict where one side rewrote a whole doc comment and the other "
                              "changed the one line next to it")
    p_break = sub.add_parser("breakage", help="name the main pull requests behind failing modules")
    p_break.add_argument("log", type=Path)
    p_break.add_argument("--main", default="origin/main")
    p_break.add_argument("--since")
    args = parser.parse_args(argv)
    global REPO
    try:
        REPO = Path(git("rev-parse", "--show-toplevel").stdout.strip())
        if args.command == "status":
            report = status(args.main)
            print(json.dumps(report, indent=2)) if args.json else print_status(report)
            return 0
        if args.command == "merge-main":
            return merge_main(args.main, commit=not args.no_commit, adjacent=args.adjacent)
        return breakage(args.log, args.main, args.since)
    except Stop as stop:
        print(f"bump_branch: {stop}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
