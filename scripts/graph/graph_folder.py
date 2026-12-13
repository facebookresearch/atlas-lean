#!/usr/bin/env python3
"""The graph's folder, graph/ or blueprint/, of a commit or of a checkout.

    python3 -I scripts/graph/graph_folder.py [COMMIT]
        print the folder's name, graph or blueprint, of COMMIT (HEAD by default) of the repository in the working
        directory; exit 1, printing nothing, when the commit has both folders, neither roadmap, one that is no folder
        or an empty one, or cannot be read
    python3 -I scripts/graph/graph_folder.py --as FOLDER COMMIT
        print a tree-ish of COMMIT whose graph folder is named FOLDER (laid_out): COMMIT itself when its own folder
        is FOLDER, else a tree that Git writes, with its folder renamed; exit 1 as above

The wiki's folder moves from blueprint/ to graph/; its roadmap/ keeps its name. Until the pull requests made before
the move have merged or moved with it, the tools read either name, commit by commit: a commit's folder is graph/ when
it has graph/roadmap, and blueprint/ when it has blueprint/roadmap. A check that compares a pull request's base with
its head works out each one's folder, and reads the base as if its folder had the head's name (laid_out): the move is
then the rename of one folder, every page keeps its path below it, and no page is added or removed.

A commit with both folders, graph/ and blueprint/, is refused, whatever each holds: a pull request made before the
move and merged after it may add files under blueprint/ (a page, a links file), which a tool reading graph/ would
silently never read. So is a commit with neither roadmap, such as a commit from before the wiki or a broken tree, and
one whose roadmap is no folder (a file, a submodule) or an empty one: every function here fails closed
(FolderError), so that no tool reads a missing wiki as an empty one, or half of it as all of it, and reports a clean
pass.

A checkout's folder is decided the same way from its files: a FolderError when it has both folders (any entry of
either name), neither roadmap folder, or an empty one. Only a module's constants, set when it is imported, possibly in
a checkout that holds no wiki at all (a sparse checkout of the scripts, a test's repository), take blueprint/ for a
checkout with neither (expected); the commands that read the wiki check the checkout first (consistent). Paths given
from the repository's root under either folder can be moved to the other (rebase), so that two commits' trees are
compared path by path.

It needs no package and imports nothing of scripts/: the workflows run it with `python3 -I`.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

NEW = "graph"
OLD = "blueprint"
# Both names, the new first.
NAMES = (NEW, OLD)
# The folder a module's constants name in a checkout with neither roadmap (expected), until a read refuses it.
DEFAULT = OLD
# The roadmap's folder, the same name in either.
ROADMAP = "roadmap"
# Either name as a regular expression's group, to match a path under either folder.
PATTERN = f"(?:{NEW}|{OLD})"
# The empty tree, in a repository of either object format: a roadmap that is one holds no page.
EMPTY_TREES = frozenset({"4b825dc642cb6eb9a060e54bf8d69288fbee4904",
                         "6ef19b41225c5369f1c104d45d8d85efa9b057b53b14b4b9b939dd74decc5321"})
# The mode of a folder in a Git tree: a submodule (160000) or a file named roadmap is no roadmap.
FOLDER_MODE = "040000"


class FolderError(ValueError):
    """A commit or checkout whose folder cannot be told: it has both folders, or neither roadmap, or one that is no
    folder or an empty one."""


def both_folders(where: str) -> FolderError:
    """The refusal of *where*, which has both folders: a checkout may keep an old folder that holds none of its work,
    only an editor's files (an .obsidian/, a .DS_Store), which the refusal names too."""
    return FolderError(f"{where} has both {NEW}/ and {OLD}/: the graph is in one folder, {NEW}/ since the move; move "
                       f"everything under {OLD}/ into {NEW}/, or delete {OLD}/ if it holds none of your work, only "
                       "files such as an editor's .obsidian/ or a .DS_Store")


def decide(has_new: bool, has_old: bool, where: str, strict: bool = True) -> str:
    """The folder of *where*, from whether it has graph/roadmap and blueprint/roadmap: both, or neither, is a
    FolderError (*strict* false lets neither read as DEFAULT, for expected alone)."""
    if has_new and has_old:
        raise FolderError(f"{where} has both {NEW}/{ROADMAP} and {OLD}/{ROADMAP}: the graph's pages are in one folder, "
                          f"{NEW}/ since the move; move the pages under {OLD}/ into {NEW}/")
    if has_new:
        return NEW
    if not has_old and strict:
        raise FolderError(f"{where} has neither {NEW}/{ROADMAP} nor {OLD}/{ROADMAP}")
    return OLD if has_old else DEFAULT


def checkout(root: Path | str) -> str:
    """The folder of the checkout at *root*, from its directories: graph when it has graph/roadmap. A checkout with
    both folders (an entry of each name, of any kind), neither roadmap, or an empty one is a FolderError: a tool that
    read it would find no page, or half of them, and could report a clean pass."""
    root = Path(root)
    if all(os.path.lexists(root / name) for name in NAMES):
        raise both_folders(f"the checkout {root}")
    found = decide((root / NEW / ROADMAP).is_dir(), (root / OLD / ROADMAP).is_dir(), f"the checkout {root}")
    with os.scandir(root / found / ROADMAP) as entries:
        if next(entries, None) is None:
            raise FolderError(f"the checkout {root} has an empty {found}/{ROADMAP}: no page to read")
    return found


def expected(root: Path | str) -> str:
    """The folder a module's constants name, set when it is imported: the checkout's (checkout), or DEFAULT when the
    checkout holds no wiki at all, such as a sparse checkout of the scripts or a test's repository, where nothing is
    read yet. Both folders are a FolderError here too. Never a read's answer: a command that reads the wiki asks
    checkout or consistent, which refuse a checkout with neither."""
    root = Path(root)
    if all(os.path.lexists(root / name) for name in NAMES):
        raise both_folders(f"the checkout {root}")
    return decide((root / NEW / ROADMAP).is_dir(), (root / OLD / ROADMAP).is_dir(), f"the checkout {root}",
                  strict=False)


# The exit status of a tool whose checkout's folder cannot be told (FolderError): it could not run, which is not a
# finding. Every tool that reads the wiki gives it, and at_import too.
REFUSED = 2


def at_import(root: Path | str) -> str:
    """expected, for a constant a module sets when it is imported: a checkout with both folders stops the program
    with an `error:` line and exit status REFUSED, as a command's own refusal does, rather than a traceback."""
    try:
        return expected(root)
    except FolderError as error:
        print(f"error: {error}", file=sys.stderr)
        raise SystemExit(REFUSED) from None


def has_commit(root: Path | str) -> bool:
    """Whether the checkout at *root* is in a Git repository whose HEAD names a commit: False only when it is in no
    repository, or in one whose branch has no commit yet. Any other failure of git (a HEAD that names a missing
    object, say) is raised, as subprocess.CalledProcessError. git runs in the C locale, whose messages are the ones
    read here, whatever the runner's language."""
    def git(*arguments: str) -> subprocess.CompletedProcess:
        return subprocess.run(["git", "-C", str(root), *arguments], capture_output=True,
                              env={**os.environ, "LC_ALL": "C", "LANGUAGE": ""})
    head = git("rev-parse", "--verify", "--quiet", "HEAD^{commit}")
    if head.returncode == 0:
        return True
    inside = git("rev-parse", "--git-dir")
    if inside.returncode and b"not a git repository" in inside.stderr.lower():
        return False
    branch = git("symbolic-ref", "-q", "HEAD")
    if inside.returncode == 0 and branch.returncode == 0:
        name = branch.stdout.decode("utf-8", "surrogateescape").strip()
        if git("rev-parse", "--verify", "--quiet", name).returncode == 1:
            return False
    failed = inside if inside.returncode else head
    raise subprocess.CalledProcessError(failed.returncode, failed.args, failed.stdout, failed.stderr)


def consistent(root: Path | str, run: Callable[..., bytes] | None = None) -> str:
    """The folder of the checkout at *root*, asked strictly (checkout), which must also be the folder of its commit
    HEAD (at, strictly): files on disk in one layout and a commit in the other (scripts of one layout laid over data
    of the other, a move not yet committed) are a FolderError, as are both folders, neither roadmap and an empty one.
    The folder; a checkout in no repository, or in one with no commit yet (has_commit), leaves the files alone to
    decide, and any other failure to read HEAD is raised. *run* runs git as in at, in *root* by default."""
    found = checkout(root)
    try:
        if not has_commit(root):
            return found
    except OSError as error:
        raise FolderError(f"the checkout {root}: git cannot run to read its commit HEAD ({error})") from None
    committed = at("HEAD", repo=root, run=run)
    if committed != found:
        raise FolderError(f"the checkout {root} has its files in {found}/ while its commit HEAD has {committed}/: "
                          "the code and the data it reads are in different layouts; check out one commit whole")
    return found


def listing_arguments(commit: str) -> list[str]:
    """The `git` arguments that list *commit*'s entries of both folders' names and of both roadmaps, each with its mode
    and object, as `from_listing` reads them (-t: a folder's own entry too, where git goes into it for its roadmap)."""
    return ["ls-tree", "-z", "-t", "--full-tree", commit, "--", NEW, OLD, f"{NEW}/{ROADMAP}", f"{OLD}/{ROADMAP}"]


def from_listing(listing: bytes | str, where: str) -> str:
    """The folder of a commit, from the output of `git` run with `listing_arguments`: a FolderError when the commit has
    both folders (an entry of each name, of any kind), a roadmap that is no folder (a file, a submodule) or an empty
    one, or neither roadmap."""
    if isinstance(listing, bytes):
        listing = listing.decode("utf-8", "surrogateescape")
    entries = {}
    for record in filter(None, listing.split("\0")):
        meta, _, path = record.partition("\t")
        mode, _, rest = meta.partition(" ")
        entries[path] = (mode, rest.rpartition(" ")[2])
    if all(name in entries for name in NAMES):
        raise both_folders(where)
    for name in NAMES:
        mode, object_id = entries.get(f"{name}/{ROADMAP}", (FOLDER_MODE, ""))
        if mode != FOLDER_MODE:
            raise FolderError(f"{where} has a {name}/{ROADMAP} that is no folder (mode {mode}): no page to read")
        if object_id in EMPTY_TREES:
            raise FolderError(f"{where} has an empty {name}/{ROADMAP}: no page to read")
    return decide(f"{NEW}/{ROADMAP}" in entries, f"{OLD}/{ROADMAP}" in entries, where)


def at(commit: str, repo: Path | str = ".", run: Callable[..., bytes] | None = None) -> str:
    """The folder of the commit *commit*: graph when its tree has graph/roadmap, a FolderError when it has both
    folders, neither roadmap, or one that is no folder or an empty one (from_listing), from Git's tree entries alone (no
    blob is read, so a partial or sparse clone answers). *run* runs git with the arguments it is given and returns its
    output, so that a script reads the commit with its own git (its guards and environment); by default, `git -C repo`.
    A commit git cannot read is that git's error (subprocess.CalledProcessError by default)."""
    if run is None:
        def run(*arguments: str) -> bytes:
            return subprocess.run(["git", "-C", str(repo), *arguments], check=True, capture_output=True).stdout
    return from_listing(run(*listing_arguments(commit)), f"the commit {commit}")


def laid_out(commit: str, folder: str, repo: Path | str = ".", run: Callable[..., bytes] | None = None) -> str:
    """A tree-ish of *commit* whose graph folder is named *folder*: *commit* itself when its folder is *folder*, and
    else a tree that Git writes (`git mktree`), *commit*'s own top-level entries with its
    folder renamed, every file below it the same object. Read through it, a commit before the move and one after it
    name each page by the same path: the move itself is no change, and what else changed between them is what
    `git diff` lists. *run* runs git as in `at`, and takes the bytes to give its standard input as `data`; by default
    `git -C repo`. A commit whose folder cannot be told (at) is a FolderError."""
    if run is None:
        def run(*arguments: str, data: bytes | None = None) -> bytes:
            return subprocess.run(["git", "-C", str(repo), *arguments], input=data, check=True,
                                  capture_output=True).stdout
    own = at(commit, run=run)
    if own == folder:
        return commit
    entries = [entry for entry in run("ls-tree", "-z", "--full-tree", commit).split(b"\0") if entry]
    renamed = [meta + b"\t" + (folder.encode() if name == own.encode() else name)
               for meta, name in (entry.split(b"\t", 1) for entry in entries)]
    return run("mktree", "-z", data=b"".join(entry + b"\0" for entry in renamed)).decode("ascii").strip()


def split(path: str) -> tuple[str | None, str]:
    """The folder a path from the repository's root is under, and the path below it; (None, path) when it is under
    neither."""
    for name in NAMES:
        if path == name:
            return name, ""
        if path.startswith(name + "/"):
            return name, path[len(name) + 1:]
    return None, path


def rebase(path: str, folder: str) -> str:
    """*path*, from the repository's root, moved under *folder* when it is under either folder; else as it is."""
    name, rest = split(path)
    if name is None or name == folder:
        return path
    return f"{folder}/{rest}" if rest else folder


def under(path: str) -> bool:
    """Whether a path from the repository's root is in either folder (the folder itself included)."""
    return split(path)[0] is not None


def is_roadmap(path: str) -> bool:
    """Whether a path from the repository's root is below either folder's roadmap/."""
    name, rest = split(path)
    return name is not None and rest.startswith(ROADMAP + "/")


def either(pattern: str) -> re.Pattern[str]:
    """A compiled regular expression for *pattern* written for one folder's paths, `{folder}` standing for either
    name: `either(r"{folder}/links/[^/]+\\.jsonl")`."""
    return re.compile(pattern.replace("{folder}", PATTERN))


def main(argv: list[str]) -> int:
    if argv[:1] in (["-h"], ["--help"]):
        print(__doc__)
        return 0
    folder = None
    if argv[:1] == ["--as"]:
        if len(argv) != 3 or argv[1] not in NAMES:
            print(__doc__, file=sys.stderr)
            return 2
        folder, argv = argv[1], argv[2:]
    if len(argv) > 1 or argv[:1] and argv[0].startswith("-"):
        print(__doc__, file=sys.stderr)
        return 2
    commit = argv[0] if argv else "HEAD"
    try:
        own = at(commit)
        print(own if folder is None else laid_out(commit, folder))
    except subprocess.CalledProcessError as error:
        message = (error.stderr or b"").decode("utf-8", "replace").strip()
        print(f"error: the commit {commit} cannot be read: {message}", file=sys.stderr)
        return 1
    except FolderError as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
