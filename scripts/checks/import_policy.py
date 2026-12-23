#!/usr/bin/env python3
"""Check the imports of the libraries' Lean files against the import policy, as text, with no Lean build.

    python3 -I scripts/checks/import_policy.py [--root DIR] [--rev REV] [--policy FILE]
        [--files PATH [PATH ...]] [--files-from LIST [--null]]

The build's compiled audit (check_axioms.lean, which check_axioms.sh runs) fails when a module of one audited library
imports a module of another library that the `mayImport` table of check_axioms.lean does not allow, as a MathlibExt
module importing CSLibExt would. This script applies that table to the import commands of the sources themselves, in
seconds, so that a check of the files a pull request changes, as the merge queue's preflight
(scripts/landing/preflight.py) makes, or of a whole tree, as `scripts/check.sh preflight` makes, catches such an
import before the build does. The build stays the authority.

The policy is read from check_axioms.lean at every run, never copied here: its library roots (`libraryRoots`, a literal
array of name literals) and its `mayImport` table, whose body may only join `source == `A` and `target == `B` tests,
in either order, with `&&`, `||` and parentheses. Comments and the text of strings are not code there, and anything
else stops the run rather than be guessed at. As check_axioms.lean applies them (its test checks that it still does), a
module belongs to the first root that prefixes its name, and an import of a module of another library is refused
unless `mayImport` allows the pair; a module outside every library, on either side, is no concern of the policy.

Lean reads imports only in a file's header: an optional `module` and `prelude`, then the import commands, each
`[public] [meta] import [all] Name`, with comments and line breaks between any two words. Each word is read only as
that grammar expects it, and a doc comment or any other word ends the header, so nothing after it is read.

With --files or --files-from (a file that lists paths, one per line, or with --null separated by NUL bytes, as
`git diff --name-only -z` writes them), it checks the listed paths that the libraries hold, relative to the repository
root, and skips the others, deleted files included; without them, everything the libraries hold: their folders and
their root modules. It reads the working tree at --root, this script's own checkout by default, or, with --rev, that
commit of the repository at --root, whose files a blobless clone downloads in one request per thousand. Of what a
library holds, each Lean file is read, and anything that is not a regular file (a symbolic link, one on the way to it,
or a submodule, which a working tree's index records) is a finding, never followed. The policy comes from the same tree
or commit, unless --policy names the check_axioms.lean to read; it must be a regular file, never a symbolic link.

It prints `path:line: message` for each import it refuses, and `path: message` for each file it cannot read (not
UTF-8, not a regular file, or a header that Lean could not parse). Exit status: 0 when every import is allowed, 1 when
one is not or such a file is found, 2 when the policy, the commit, the list of paths, a file or a folder cannot be read
at all.
"""
from __future__ import annotations

import argparse
import os
import posixpath
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
POLICY_PATH = "scripts/checks/check_axioms.lean"
EMPTY_TREE = "4b825dc642cb6eb9a060e54bf8d69288fbee4904"  # git's empty tree: a diff from it lists every file
NOT_A_FILE = "not a regular file (a symbolic link, one on the way to it, or a submodule), which a library may not hold"
FILE_MODES = ("100644", "100755")  # git's modes of a regular file
BATCH = 1000  # paths per git command: within a command line's length, and one download each in a blobless clone
# What opens a comment or a string, and what holds a quote or a comment mark without opening one: a «…» name part, and
# the character '"'.
MARK = re.compile(r"""«[^»]*»|--|/-|(?<![\w'!?])r(#*)"|"|'\\?"'""")
IDENT = r"(?:«[^»]*»|[^\W\d][\w'!?]*)"  # a component of a Lean name: «quoted», or an identifier
NAME = re.compile(IDENT + r"(?:\." + IDENT + r")*")
PART = re.compile(r"«([^»]*)»|([^\W\d][\w'!?]*)")
SPACE = re.compile(r"\s+")
DEF = r"^(?:@\[[^\]\n]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*def\s+"  # a definition, at a line's start
FIRST_COLUMN = re.compile(r"^\S", re.M)  # the next command
TOKEN = re.compile(r"&&|\|\||==|[()]|`[^\s()`]*|[^\s()`&|=]+|\S")  # in mayImport's body

Name = tuple[str, ...]  # a Lean name's components, without their «» quotes


class Unreadable(Exception):
    """The policy, a commit, the list of paths, or a file that cannot be read."""


def line_of(text: str, index: int) -> int:
    return text.count("\n", 0, index) + 1


def comment_end(text: str, start: int) -> int:
    """Where the comment that starts at `start`, a `--` line or a `/-` block with the blocks nested in it, ends."""
    if text.startswith("--", start):
        end = text.find("\n", start)
        return len(text) if end < 0 else end
    depth, i = 0, start
    while True:
        opening, closing = text.find("/-", i), text.find("-/", i)
        if closing < 0:
            raise Unreadable(f"unterminated comment at line {line_of(text, start)}")
        if 0 <= opening < closing:
            depth, i = depth + 1, opening + 2
        else:
            depth, i = depth - 1, closing + 2
            if depth == 0:
                return i


def strip_comments(text: str) -> str:
    """`text` with every comment, and the inside of every string literal, blanked and its line breaks kept: what is
    left is code, which no comment or string can imitate, as a definition quoted in a string would."""
    out, i = [], 0
    while match := MARK.search(text, i):
        out.append(text[i:match.start()])
        mark, start = match.group(), match.start()
        if mark.startswith(("'", "«")):  # a name part or the character '"', kept whole: they open nothing
            out.append(mark)
            end = match.end()
        elif mark.endswith('"'):
            if mark == '"':  # a string, whose escapes may hold a quote
                end = match.end()
                while end < len(text) and text[end] != '"':
                    end += 2 if text[end] == "\\" else 1
                closing = '"'
            else:  # a raw string, r"…" or r#"…"#, without escapes
                closing = '"' + match.group(1)
                end = text.find(closing, match.end())
                end = len(text) if end < 0 else end
            if end >= len(text):
                raise Unreadable(f"unterminated string literal at line {line_of(text, start)}")
            out.append(mark + re.sub(r"[^\n]", " ", text[match.end():end]) + closing)
            end += len(closing)
        else:
            end = comment_end(text, start)
            out.append(re.sub(r"[^\n]", " ", text[start:end]))
        i = end
    return "".join(out) + text[i:]


def name_parts(text: str) -> Name | None:
    """The components of the Lean name `text`, as `Foo.«Bar Baz».Qux`, or None when it is not one."""
    return tuple(quoted or plain for quoted, plain in PART.findall(text)) if NAME.fullmatch(text) else None


def dotted(name: Name) -> str:
    return ".".join(name)


def module_path(path: str) -> str:
    """The path relative to a library's Lake source directory, which does not change its module name."""
    for prefix in ("library/tests/", "library/", "publications/", "verified-software/"):
        if path.startswith(prefix):
            return path.removeprefix(prefix)
    return path


def module_of(path: str) -> Name | None:
    """The module of the Lean file at `path`, relative to the repository root; None for any other file."""
    return tuple(module_path(path).removesuffix(".lean").split("/")) if path.endswith(".lean") else None


# --------------------------------------------------------------------------------------------------
# The policy


def literal(token: str, where: str) -> Name:
    """The name that the name literal `token` (`` `Foo.Bar ``) stands for."""
    name = name_parts(token[1:]) if token.startswith("`") else None
    if name is None:
        raise Unreadable(f"{where} in {POLICY_PATH}: `{token}` is not a name literal")
    return name


def definition(code: str, signature: str, what: str) -> tuple[re.Match, str]:
    """The one definition whose signature `signature` matches, at the start of a line of `code`, and its body: the text
    after `:=` up to the next line that starts in the first column."""
    found = list(re.finditer(DEF + signature + r"\s*:=", code, re.M))
    if len(found) != 1:
        raise Unreadable(f"{POLICY_PATH} has {len(found)} definitions of {what} in the form this script reads, not one")
    end = FIRST_COLUMN.search(code, found[0].end())
    return found[0], code[found[0].end():end.start() if end else len(code)]


class Table:
    """The body of mayImport, as a test of one pair of roots: `||` of `&&` of `(…)` or `a == b` tests, where a and b
    are a parameter or a name literal. It is parsed again for each pair; the first parse fails on any other body."""

    def __init__(self, body: str, source: str, target: str):
        self.tokens = TOKEN.findall(body)
        self.parameters = {source: 0, target: 1}
        self.allows(((), ()))

    def allows(self, pair: tuple[Name, Name]) -> bool:
        self.pair, self.position = pair, 0
        value = self.disjunction()
        if self.position < len(self.tokens):
            raise Unreadable(f"mayImport in {POLICY_PATH}: unexpected `{self.tokens[self.position]}`")
        return value

    def peek(self) -> str | None:
        return self.tokens[self.position] if self.position < len(self.tokens) else None

    def take(self, expected: str | None = None) -> str:
        token = self.peek()
        if token is None or expected not in (None, token):
            raise Unreadable(f"mayImport in {POLICY_PATH}: expected {expected or 'a test'}, found "
                             + (f"`{token}`" if token else "the end"))
        self.position += 1
        return token

    def disjunction(self) -> bool:
        value = self.conjunction()
        while self.peek() == "||":
            self.take()
            right = self.conjunction()  # parsed whatever the left side's value
            value = value or right
        return value

    def conjunction(self) -> bool:
        value = self.test()
        while self.peek() == "&&":
            self.take()
            right = self.test()
            value = value and right
        return value

    def test(self) -> bool:
        if self.peek() == "(":
            self.take()
            value = self.disjunction()
            self.take(")")
            return value
        left = self.operand()
        self.take("==")
        return left == self.operand()

    def operand(self) -> Name:
        token = self.take()
        if token in self.parameters:
            return self.pair[self.parameters[token]]
        return literal(token, "mayImport")


class Policy:
    """The library roots, in check_axioms.lean's order, and each pair of distinct roots whose import mayImport
    allows."""

    def __init__(self, roots: tuple[Name, ...], allowed: frozenset[tuple[Name, Name]]):
        self.roots, self.allowed = roots, allowed

    def library(self, module: Name) -> Name | None:
        """The first root that prefixes `module`, as libraryOf? finds it."""
        return next((root for root in self.roots if module[:len(root)] == root), None)

    def holds(self, path: str) -> Name | None:
        """The library whose folder holds the file at `path`, or whose root module it is."""
        return self.library(tuple(module_path(path).removesuffix(".lean").split("/")))

    def violations(self, path: str, text: str) -> list[tuple[int, str]]:
        """(line, message) for each import in the header of `text`, the file at `path`, that the policy refuses."""
        module = module_of(path)
        source = self.library(module) if module else None
        refused = []
        for line, imported in header_imports(text) if source else []:
            target = self.library(imported)
            if target not in (None, source) and (source, target) not in self.allowed:
                allowed = [dotted(root) for root in self.roots if (source, root) in self.allowed]
                why = (f"of the other audited libraries, {dotted(source)} may import only {', '.join(allowed)}"
                       if allowed else f"{dotted(source)} may import no other audited library")
                refused.append((line, f"{dotted(module)} must not import {dotted(imported)} ({why})"))
        return refused


def parse_policy(text: str) -> Policy:
    """The policy of check_axioms.lean, whose text is `text`."""
    code = strip_comments(text)
    _, body = definition(code, r"libraryRoots\s*:\s*Array\s+Lean\.Name", "libraryRoots")
    listing = re.fullmatch(r"\s*#\[([^\[\]]*)\]\s*", body)
    if not listing or not listing.group(1).strip():
        raise Unreadable(f"libraryRoots in {POLICY_PATH} is not a literal array of names")
    roots = tuple(literal(item.strip(), "libraryRoots") for item in listing.group(1).split(","))
    signature, body = definition(code, r"mayImport\s*\(\s*(\w+)\s+(\w+)\s*:\s*Lean\.Name\s*\)\s*:\s*Bool", "mayImport")
    table = Table(body, signature.group(1), signature.group(2))
    return Policy(roots, frozenset((source, target) for source in roots for target in roots
                                   if source != target and table.allows((source, target))))


# --------------------------------------------------------------------------------------------------
# Imports


def header_imports(text: str) -> list[tuple[int, Name]]:
    """(line, module) for each import in the header of the Lean file whose text is `text`."""
    text = text.removeprefix("\ufeff")

    def word(i: int) -> tuple[int, re.Match | None]:
        """Where the next word starts, after white space and comments, and the name there, if one is; a doc comment,
        which belongs to the declaration after it, ends the header."""
        while True:
            if space := SPACE.match(text, i):
                i = space.end()
            elif text.startswith(("/--", "/-!"), i):
                return i, None
            elif text.startswith(("--", "/-"), i):
                i = comment_end(text, i)
            else:
                return i, NAME.match(text, i)

    imports = []
    at, name = word(0)
    for keyword in ("module", "prelude"):
        if name and name.group() == keyword:
            at, name = word(name.end())
    while name and name.group() in ("public", "meta", "import"):
        while name and name.group() in ("public", "meta"):
            at, name = word(name.end())
        if not name or name.group() != "import":
            break  # a command that begins with `public` or `meta`, as `public section` does
        line = line_of(text, at)
        at, name = word(name.end())
        if name and name.group() == "all":
            at, name = word(name.end())
        end = name.end() if name else at
        if not name or not (end == len(text) or text[end].isspace() or text.startswith(("--", "/-"), end)):
            raise Unreadable(f"the import at line {line} names no module")
        imports.append((line_of(text, at), name_parts(name.group())))
        at, name = word(end)
    return imports


# --------------------------------------------------------------------------------------------------
# Files


def git(root: Path, *args: str, data: bytes | None = None) -> bytes:
    process = subprocess.run(["git", "--literal-pathspecs", "-C", str(root), *args], input=data, capture_output=True)
    if process.returncode:
        raise Unreadable(f"git {args[0]}: {process.stderr.decode(errors='replace').strip()[:300]}")
    return process.stdout


def commit_of(root: Path, rev: str) -> str:
    try:
        if not rev.startswith("-"):
            return git(root, "rev-parse", "--verify", "--quiet", f"{rev}^{{commit}}").decode().strip()
    except Unreadable:
        pass
    raise Unreadable(f"{rev} is no commit of the repository at {root}")


def commit_entries(root: Path, commit: str, pathspecs: list[str]) -> list[tuple[str, str, str]]:
    """(mode, blob, path) for each file at `commit` that `pathspecs` name, as git lists them."""
    entries = []
    for start in range(0, len(pathspecs), BATCH):
        for record in git(root, "ls-tree", "-r", "-z", commit, "--", *pathspecs[start:start + BATCH]).split(b"\0"):
            if record:
                meta, path = record.split(b"\t", 1)
                mode, _, blob = meta.decode().split()
                entries.append((mode, blob, path.decode("utf-8", "surrogateescape")))
    return entries


def commit_files(root: Path, commit: str, entries: list[tuple[str, str, str]]):
    """(path, bytes or None) for each entry, a thousand at a time, None for one that is not a regular file (a symbolic
    link or a submodule). A blobless clone, as a CI job may make, would download each missing file in a request of its
    own: a diff from the empty tree first makes git download each thousand in one."""
    for start in range(0, len(entries), BATCH):
        batch = entries[start:start + BATCH]
        files = [(blob, path) for mode, blob, path in batch if mode in FILE_MODES]
        if files:
            git(root, "diff", "--no-renames", "--numstat", EMPTY_TREE, commit, "--", *(path for _, path in files))
        out = git(root, "cat-file", "--batch", data="".join(blob + "\n" for blob, _ in files).encode())
        position, read = 0, {}
        for blob, path in files:
            end = out.find(b"\n", position)
            header = out[position:end].split() if end >= 0 else []
            if len(header) != 3 or header[0].decode() != blob or not header[2].isdigit():
                raise Unreadable(f"git cat-file gave no object {blob} for {path}")
            position = end + 1 + int(header[2]) + 1
            read[path] = out[end + 1:position - 1]
        for _, _, path in batch:
            yield path, read.get(path)


def index_submodules(root: Path, places: list[str]) -> set[str]:
    """The submodules that the index records under `places` when `root` is the top of a git work tree: a checkout may
    leave one as an empty folder, or fill it with another repository's files. None when `root` is no such top."""
    top = subprocess.run(["git", "-C", str(root), "rev-parse", "--show-toplevel"], capture_output=True, text=True)
    if top.returncode or os.path.realpath(top.stdout.removesuffix("\n")) != os.path.realpath(root):
        return set()
    return {record.split(b"\t", 1)[1].decode("utf-8", "surrogateescape")
            for record in git(root, "ls-files", "--stage", "-z", "--", *places).split(b"\0")
            if record.startswith(b"160000 ")}


def tree_paths(root: Path, places: list[str], submodules: set[str]) -> list[str]:
    """Each Lean file, symbolic link and submodule of the working tree at `root` under the folders of `places`, or at
    one of them. Links and submodules are listed, never entered; a folder that cannot be read stops the run."""
    def fail(error: OSError):
        raise Unreadable(f"{error.filename} cannot be read: {error.strerror or error}")

    found = sorted(submodules)
    for place in places:
        top = os.path.join(root, place)
        if place in submodules:
            continue
        if os.path.islink(top) or (place.endswith(".lean") and os.path.lexists(top)):
            found.append(place)
        elif os.path.isdir(top):
            for folder, folders, names in os.walk(top, onerror=fail):
                relative_folder = os.path.relpath(folder, root)
                found += [posixpath.join(relative_folder, name) for name in names
                          if name.endswith(".lean") or os.path.islink(os.path.join(folder, name))]
                found += [posixpath.join(relative_folder, name) for name in folders
                          if os.path.islink(os.path.join(folder, name))]
                folders[:] = [name for name in folders if posixpath.join(relative_folder, name) not in submodules]
    return sorted(set(found))


def tree_files(root: Path, paths: list[str], submodules: set[str]):
    """(path, bytes or None) for each of `paths` in the working tree at `root` that is a Lean file or not a regular
    file, None for the latter: a symbolic link, one on the way to it, a submodule or a file of one, or any other file
    that is not a folder."""
    real_root = os.path.realpath(root)
    for path in paths:
        file = os.path.join(root, path)
        if any(path == module or path.startswith(module + "/") for module in submodules):
            yield path, None
        elif not os.path.lexists(file):
            continue  # deleted, or never there
        elif os.path.realpath(file) != os.path.join(real_root, path):
            yield path, None
        elif os.path.isfile(file):
            if path.endswith(".lean"):
                yield path, read_bytes(Path(file), path)
        elif not os.path.isdir(file):  # a folder's files are listed by themselves
            yield path, None


def regular_bytes(folder: str | Path, path: str) -> bytes | None:
    """The bytes of the regular file at `path` in `folder`, reached without a symbolic link; None for anything else."""
    file = os.path.join(folder, path)
    if os.path.realpath(file) != os.path.normpath(os.path.join(os.path.realpath(folder), path)) \
            or not os.path.isfile(file):
        return None
    return read_bytes(Path(file), path)


def relative(path: str) -> str:
    """`path` as the repository's own listings name it: from its root, with no `.` or `..` component."""
    normal = posixpath.normpath(path)
    if normal.startswith(("/", "../")) or normal == "..":
        raise Unreadable(f"{path} is not a path inside the repository")
    return normal


def read_bytes(file: Path, what: str) -> bytes:
    try:
        return file.read_bytes()
    except OSError as error:
        raise Unreadable(f"{what} cannot be read: {error.strerror or error}") from None


def decoded(data: bytes, what: str) -> str:
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError as error:
        raise Unreadable(f"{what} is not UTF-8 ({error.reason} at byte {error.start})") from None


def shown(text: str) -> str:
    """`text` as one printable line: what a file holds, or its name, cannot forge another line of the output."""
    return "".join(char if char.isprintable() else repr(char)[1:-1] for char in text)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=ROOT, help="the repository to check (default: this checkout)")
    parser.add_argument("--rev", help="check this commit of the repository rather than its working tree")
    parser.add_argument("--policy", type=Path, help=f"the {POLICY_PATH} to take the policy from (default: the one of "
                        "the tree or commit checked): a regular file, reached without a symbolic link from the current "
                        "folder, or, for an absolute path, not itself one")
    parser.add_argument("--files", nargs="+", default=[], metavar="PATH",
                        help="check only these paths, relative to the repository root")
    parser.add_argument("--files-from", type=Path, metavar="LIST", help="check only the paths that LIST names, one per "
                        "line, relative to the repository root")
    parser.add_argument("--null", "-z", action="store_true", help="the paths of LIST are separated by NUL bytes")
    args = parser.parse_args(argv)
    try:
        listed = None
        if args.files or args.files_from is not None:
            listed = list(args.files)
            if args.files_from is not None:
                listing = read_bytes(args.files_from, str(args.files_from)).decode("utf-8", "surrogateescape")
                listed += listing.split("\0" if args.null else "\n")
            listed = [relative(path) for path in listed if path]
        commit = commit_of(args.root, args.rev) if args.rev else None
        if args.policy:  # a CI job's base checkout may name its own copy
            table = (regular_bytes(args.policy.parent, args.policy.name) if args.policy.is_absolute()
                     else regular_bytes(os.getcwd(), str(args.policy)))
            if table is None:
                raise Unreadable(f"{args.policy} is not a regular file reached without a symbolic link")
        elif commit:  # the entry at that very path: not a file under a folder of that name
            entries = [entry for entry in commit_entries(args.root, commit, [POLICY_PATH]) if entry[2] == POLICY_PATH]
            table = next(commit_files(args.root, commit, entries), (None, None))[1]
        else:
            table = regular_bytes(args.root, POLICY_PATH)
        if table is None:
            raise Unreadable(f"{args.rev or args.root} has no {POLICY_PATH} that is a regular file")
        policy = parse_policy(decoded(table, POLICY_PATH))
        # Without a list, everything under a root's folder or at a root's own module. Of what a library holds, each Lean
        # file is read, and anything that is not a regular file is a finding.
        prefixes = {"Publications": "publications/", "VerifiedSoftware": "verified-software/"}
        roots = [prefixes.get(name[0], "library/tests/" if name[0].endswith("Test") else "library/") + "/".join(name)
                 for name in policy.roots]
        places = [path for root in roots for path in (root, root + ".lean")]
        wanted = None if listed is None else [path for path in dict.fromkeys(listed) if policy.holds(path)]
        if commit:
            entries = commit_entries(args.root, commit, places if wanted is None else wanted)
            files = commit_files(args.root, commit, [(mode, blob, path) for mode, blob, path in entries
                                                     if policy.holds(path) and (path.endswith(".lean")
                                                                                or mode not in FILE_MODES)])
        else:
            submodules = {path for path in index_submodules(args.root, places) if policy.holds(path)}
            paths = tree_paths(args.root, places, submodules) if wanted is None else wanted
            files = tree_files(args.root, [path for path in paths if policy.holds(path)], submodules)
        findings, checked = [], 0
        for path, data in files:
            checked += 1
            try:
                if data is None:
                    raise Unreadable(NOT_A_FILE)
                findings += [(path, line, message) for line, message in
                             policy.violations(path, decoded(data, "the file"))]
            except Unreadable as error:
                findings.append((path, 0, str(error)))
    except Unreadable as error:
        print(f"FAIL [imports]: {shown(str(error))}", file=sys.stderr)
        return 2
    for path, line, message in sorted(findings):
        print(shown(f"{path}:{line}: {message}" if line else f"{path}: {message}"))
    sys.stdout.flush()  # the findings before the summary, in a log that holds both streams
    if findings:
        print(f"FAIL [imports]: {len(findings)} finding(s) in {checked} Lean file(s): imports that the import policy "
              f"(mayImport in {POLICY_PATH}) refuses, or files that cannot be read.", file=sys.stderr)
        return 1
    print(f"ok [imports]: the {checked} Lean file(s) checked import only what the import policy allows.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
