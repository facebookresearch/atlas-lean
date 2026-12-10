#!/usr/bin/env python3
"""Stage 1 of the move of the wiki's folder from blueprint/ to graph/ (graph/roadmap/ keeps its name): one run,
re-runnable and deterministic, on a clean checkout of the base it names.

    python3 scripts/graph/rename_blueprint_to_graph.py --base SHA [--tsv FILE] [--with-root-docs]

1. It refuses unless the checkout is clean, untracked files included, and whole (no sparse checkout, no file with
   the skip-worktree bit, every tracked file outside the wiki's folder readable, all read before anything moves),
   and HEAD is SHA, a full commit id, and it refuses a checkout with both folders, graph/ and blueprint/, whatever
   each holds, as scripts/graph/graph_folder.py does. A checkout that has already moved (graph/roadmap there, no
   blueprint/) says so and goes straight to the report (step 5), so a second run on the result gives the same report
   and the same tree;
   there it refuses an untracked or unstaged file, and any staged change but the move's own: graph/ must be
   blueprint/ as committed, and every other staged file the rewrite of its committed text.
2. `git mv blueprint graph`: every page keeps its path below the folder, and the links, all relative, stay valid.
3. It rewrites the paths that name the folder, in the files outside graph/, line by line, with the table REWRITES
   (each rule a pattern and its replacement), never a blanket replace of the word: relative links
   (`../../blueprint/…`), paths from the repository's root (`blueprint/links/…`), the folder given to Autoform
   (`autoform check blueprint`) or to Git (`-- blueprint`), and the folder's name as a string (`"blueprint"`).
4. It never touches .github/ (stage 0 made the workflows read either name), v1/ (its archived projects have their
   own blueprint/ folders), README.md and CONTRIBUTING.md (their lines are printed, old and new, for the
   maintainer's approval), graph/ itself, autoform/, the mathgraph map (a frozen record, FROZEN), the word blueprint
   in prose, file names (requirements-blueprint.txt, blueprint-pages.yml, check_blueprint_site.py, blueprint.css),
   URLs pinned to a commit or outside the repository, the lines that name both folders (stage 0's code and texts
   that read either), and the tests of a base with blueprint/ and a head with graph/ (KEEP, by class, function or
   module-level name). A few lines are written by hand (SPECIAL, whole lines): a comment whose sentence the move
   would break across two lines, and a historical figure, which names the folder it was measured in.
5. It reports every `blueprint/` left outside graph/, each against the list EXPECTED, and fails on any the list does
   not explain. Then it stages everything (`git add -A`) and prints the tree, `git write-tree`, which a reviewer
   compares with their own run on the same base.

--tsv FILE writes one row per file outside graph/ whose content changes: its path, its number of rewrites and its
kind (code, test, docs or config). --with-root-docs, once the maintainer has approved README.md's and
CONTRIBUTING.md's lines, also commits: the move, as MOVE_TITLE, then those lines as printed, and nothing else in
either file, as a commit of its own, ROOT_DOCS_TITLE, and prints the second tree too; without it nothing is
committed. The exit status is 0 when done, 1 when a match is unexplained (the run stops
before it stages its rewrites; `git reset --hard` and `git clean -fd` restore the checkout), 2 when it refuses to
run.
"""
from __future__ import annotations

import argparse
import ast
import fnmatch
import os
import re
import subprocess
import sys
from pathlib import Path

OLD, NEW = "blueprint", "graph"
ROOT = Path(__file__).resolve().parents[2]
SELF = "scripts/graph/rename_blueprint_to_graph.py"
# What is never rewritten: whole folders, and files by path.
NEVER_FOLDERS = (".github/", "graph/", "autoform/", "v1/")
NEVER_FILES = ("README.md", "CONTRIBUTING.md")
# For the maintainer's approval: their lines are printed as the table would rewrite them, and left as they are.
FOR_APPROVAL = ("README.md", "CONTRIBUTING.md")
# The mathgraph import map, a frozen record (its lines are never edited): its pages keep their blueprint/ paths, which
# check_mathgraph_map reads under each tree's graph folder (graph_folder.rebase).
FROZEN = ("scripts/mathgraph-map.jsonl",)
# Files that name the old folder on purpose: the helper that reads either folder, this script and their tests.
KEEP_FILES = ("scripts/graph/graph_folder.py", "scripts/graph/test_graph_folder.py", SELF,
              "scripts/graph/test_rename_blueprint_to_graph.py")
# The tests of a base with blueprint/ and a head with graph/, by file and qualified name (a class, a function in one,
# or a module-level assignment's name): they build the old layout on purpose, or test both folders side by side.
KEEP = {
    "scripts/test_ci_scope.py": ("SKIPPED", "BUILT"),
    "scripts/landing/test_preflight.py": ("CheckCodeTests.test_code_and_data",),
    "scripts/graph/test_check_pages.py": ("GraphFolder", "NoCleanPassOnAWrongRoot"),
    "scripts/graph/test_sync_wiki.py": ("ScopedRunAcrossTheMove",),
    "scripts/graph/test_graph_batch.py": ("GraphFolderReads",),
    "scripts/graph/test_cards.py": ("AcrossTheMove",),
    "scripts/graph/test_check_mathgraph_map.py": ("AcrossTheMove",),
    "scripts/landing/test_remerge_bookkeeping.py": ("GraphFolder",),
    "scripts/website/test_blueprint_workflow.py": (
        "GraphSyncWorkflowTests.test_the_move_to_graph_is_no_change_of_the_graph_files",),
}
# Whole lines written by hand, by file: (the line as it is, the line after the move). A line given as itself is kept.
SPECIAL = {
    # A comment whose sentence runs over two lines, one naming each folder: only its blueprint/ line would be rewritten.
    "scripts/website/test_blueprint_workflow.py": (
        ("        # the wiki has moved there and blueprint/ before.",) * 2,
        ("        graph's folder is blueprint/ (GRAPH_DIR, and BASE_TREE the base); when *moved*, HEAD also moves "
         "blueprint/",
         "        graph's folder is graph/ (GRAPH_DIR, and BASE_TREE the base); when *moved*, the base has "
         "blueprint/ and"),
        ("        to graph/, and the step that finds the graph's folder runs first, as in the workflow.",
         "        HEAD moves it to graph/, and the step that finds the graph's folder runs first, as in the workflow."),
    ),
    # A test of path arithmetic under a folder it names /repo/blueprint: its relative path keeps that folder's name.
    "scripts/graph/test_generate_wiki_navigation.py": (
        ('                     Path("/repo"), Path("/other/blueprint/roadmap"), Path("blueprint/roadmap")):',) * 2,
    ),
    # A figure measured on 24 and 25 November, when the folder was blueprint/.
    "docs/contributing/graph-in-pull-requests.md": (
        ("  `blueprint/links/` in 18%, folder pages in 16% and `scripts/wiki-sync.json`",
         "  `blueprint/links/` (now `graph/links/`) in 18%, folder pages in 16% and"),
        ("  in 13%. One rewrite of `scripts/wiki-sync.json`",
         "  `scripts/wiki-sync.json` in 13%. One rewrite of `scripts/wiki-sync.json`"),
    ),
}
# A line that names both folders reads either (stage 0): `graph/` as a path from the root, or "graph" as a name.
BOTH = re.compile(r'(?<![\w./-])graph/|(["\'])graph\1|\bgraph_folder\.(?:NEW|OLD)\b')
# The rules, in order, each applied to every line of every file it covers: (name, globs, pattern, replacement).
TEXT = ("*",)
CODE = ("*.py", "*.sh", "*.toml", "*.yml", "*.yaml", "*.json", "*.js")
REWRITES = (
    ("relative link", TEXT, re.compile(r"((?:\.\./)+)blueprint/"), r"\1graph/"),
    # A link to main's file, which the move leaves at its new path (GitHub redirects no renamed path).
    ("link to main", TEXT, re.compile(r"(github\.com/facebookresearch/atlas-lean/(?:blob|tree|raw)/main/)blueprint/"),
     r"\1graph/"),
    # Not after a word character, `.`, `/` or `-` (leanblueprint/, a URL's path, ../): `REV:blueprint/…` and a line
    # break written `\n` before it are paths from the root too.
    ("path from the root", TEXT, re.compile(r"(?:(?<![\w./@%~+-])|(?<=\\n))blueprint/"), "graph/"),
    ("folder given to Autoform", TEXT,
     re.compile(r"\b(autoform (?:check|render|audit|work list|links|move|skeleton|search))\s+blueprint\b"),
     r"\1 graph"),
    ("folder given to Git", TEXT, re.compile(r"(\bgit\b[^\n`]*?\s(?:--|-fd))\s+blueprint(?=[\s`'\")]|$)"), r"\1 graph"),
    # A string or bytes literal: "blueprint", 'blueprint', b"blueprint".
    ("folder's name", CODE, re.compile(r"""(?<![\w/.-])(b?)(["'])blueprint\2"""), r"\1\2graph\2"),
)
# Every `blueprint/` left outside graph/ must be one of these: (name, path globs, pattern of the line or None).
REMAINING = re.compile(r"blueprint/")
EXPECTED = (
    (".github/ is never touched: stage 0 made the workflows and CODEOWNERS read either folder", (".github/*",), None),
    ("v1/ is never touched: the archived projects' own blueprint/ folders", ("v1/*",), None),
    ("README.md and CONTRIBUTING.md: for the maintainer's approval (printed above)", FOR_APPROVAL, None),
    ("the helper that reads either folder, this script and their tests", KEEP_FILES, None),
    ("the mathgraph import map, a frozen record, read under each tree's graph folder", FROZEN, None),
    ("autoform/: AutoformBot takes the folder as an argument; its own strings stay", ("autoform/*",), None),
    ("a URL pinned to a commit", TEXT, re.compile(r"/(?:blob|tree|raw)/[0-9a-f]{7,40}/(?:[^\s)]*/)?blueprint/")),
    ("a URL outside the repository (Lean blueprint, other projects)", TEXT,
     re.compile(r"https?://(?!github\.com/facebookresearch/atlas-lean/(?:blob|tree)/main/)\S*blueprint/"
                r"|leanblueprint/")),
    ("a line written by hand for the move (SPECIAL)", TEXT, None),
    ("a line that names both folders: stage 0's code and texts, which read either", TEXT, None),
    ("a test of a base with blueprint/ and a head with graph/ (KEEP)", TEXT, None),
)


MOVE_TITLE = "Move the wiki's folder from blueprint/ to graph/"
ROOT_DOCS_TITLE = "README/CONTRIBUTING: follow the rename to graph/"


class Refused(Exception):
    """A reason the run refuses to start."""


def git(*args: str, data: bytes | None = None, check: bool = True) -> str:
    result = subprocess.run(["git", "-C", str(ROOT), *args], input=data, capture_output=True)
    if check and result.returncode:
        raise Refused(f"git {' '.join(args[:2])} failed: {result.stderr.decode('utf-8', 'replace').strip()}")
    return result.stdout.decode("utf-8", "surrogateescape")


def matches(path: str, globs) -> bool:
    return any(fnmatch.fnmatchcase(path, glob) or fnmatch.fnmatchcase(path.rsplit("/", 1)[-1], glob) for glob in globs)


def never(path: str) -> bool:
    return path.startswith(NEVER_FOLDERS) or path in NEVER_FILES


def kept_lines(path: str, text: str) -> set[int]:
    """The lines (1-based) of the KEEP regions of *path*, a Python file: its classes and functions by qualified name,
    and its module-level assignments by the name they assign."""
    wanted = KEEP.get(path)
    if not wanted:
        return set()
    found: set[int] = set()

    def walk(node, prefix: str) -> None:
        for child in ast.iter_child_nodes(node):
            if isinstance(child, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                name = f"{prefix}{child.name}"
                if name in wanted:
                    found.update(range(child.lineno - len(child.decorator_list), child.end_lineno + 1))
                walk(child, f"{name}.")
            elif not prefix and isinstance(child, (ast.Assign, ast.AnnAssign)):
                targets = child.targets if isinstance(child, ast.Assign) else [child.target]
                if any(isinstance(target, ast.Name) and target.id in wanted for target in targets):
                    found.update(range(child.lineno, child.end_lineno + 1))

    walk(ast.parse(text), "")
    return found


def rewrite_line(path: str, line: str) -> tuple[str, int]:
    count = 0
    for _name, globs, pattern, replacement in REWRITES:
        if matches(path, globs):
            line, done = pattern.subn(replacement, line)
            count += done
    return line, count


def kind(path: str) -> str:
    name = path.rsplit("/", 1)[-1]
    if (name.startswith("test_") and name.endswith(".py")) or name == "test_scripts.sh" or "/fixtures/" in path:
        return "test"
    if name.endswith((".py", ".sh", ".js", ".lean")):
        return "code"
    if name.endswith(".md"):
        return "docs"
    return "config"


def tracked() -> list[str]:
    return sorted(path for path in git("ls-files", "-z").split("\0") if path)


def read(path: str) -> str | None:
    """The text of the tracked file *path*; None for a binary file or a submodule's folder. A tracked file that cannot
    be read refuses the run (Refused): skipping it would give another tree."""
    try:
        return (ROOT / path).read_bytes().decode("utf-8")
    except (UnicodeDecodeError, IsADirectoryError):
        return None
    except OSError as error:
        raise Refused(f"the tracked file {path} cannot be read ({error.strerror}): run on a whole checkout") from None


def whole_checkout() -> None:
    """Refused unless every tracked file is checked out: no sparse checkout (core.sparseCheckout) and no file with
    the skip-worktree bit (`git ls-files -t` shows S), whose missing files would leave their paths unrewritten and
    give another tree."""
    if git("config", "--bool", "core.sparseCheckout", check=False).strip() == "true":
        raise Refused("the checkout is sparse (core.sparseCheckout): run on a whole checkout")
    if skipped := [line[2:] for line in git("ls-files", "-t").splitlines() if line.startswith("S ")]:
        raise Refused(f"{len(skipped)} tracked files are skipped from the worktree, first {skipped[0]}: run on a whole "
                      "checkout")
    # Every file the run reads, read now, before `git mv`: one it cannot read stops it with nothing moved.
    for path in tracked():
        if not path.startswith((f"{OLD}/", f"{NEW}/")):
            read(path)


def rewritten(path: str) -> bool:
    """Whether the move may rewrite *path*'s text at all."""
    return not (never(path) or path in KEEP_FILES or path in FROZEN)


def rewrite_text(path: str, text: str) -> tuple[str, int]:
    """*path*'s text as the move leaves it, and its number of rewrites: the SPECIAL lines as written, the KEEP regions
    and the lines that name both folders as they are, every other line through the table."""
    special = dict(SPECIAL.get(path, ()))
    if not rewritten(path) or (OLD not in text and not special):
        return text, 0
    keep = kept_lines(path, text) if path.endswith(".py") else set()
    lines = text.split("\n")
    total = 0
    for number, line in enumerate(lines, 1):
        if line in special:
            lines[number - 1] = special[line]
            total += special[line] != line
            continue
        if OLD not in line or number in keep or BOTH.search(line):
            continue
        lines[number - 1], done = rewrite_line(path, line)
        total += done
    return "\n".join(lines), total


def rewrite_all() -> dict[str, int]:
    """Step 3: each file outside graph/ that the move changes, rewritten in place; its number of rewrites."""
    counts: dict[str, int] = {}
    for path in tracked():
        if not rewritten(path):
            continue
        text = read(path)
        if text is None:
            continue
        new, total = rewrite_text(path, text)
        if new != text:
            (ROOT / path).write_bytes(new.encode("utf-8"))
            counts[path] = total
    return counts


def staged_is_the_move() -> None:
    """Refused unless what is staged on an already-moved checkout is the move's own result, which `git add -A` turns
    into the tree: graph/ exactly blueprint/ as committed, no blueprint/ left, and every other staged change the
    rewrite of a file's committed text, nothing added or deleted."""
    tree = git("write-tree").strip()
    if git("rev-parse", "--verify", "-q", f"{tree}:{OLD}", check=False).strip():
        raise Refused(f"the index still holds {OLD}/: `git reset --hard` and `git clean -fd` and run again")
    if git("rev-parse", f"{tree}:{NEW}").strip() != git("rev-parse", f"HEAD:{OLD}").strip():
        raise Refused(f"the staged {NEW}/ is not {OLD}/ as committed: `git reset --hard` and `git clean -fd` and run "
                      "again")
    entries = git("diff", "--cached", "--no-renames", "--name-status", "-z", "HEAD", "--", ".", f":(exclude){OLD}",
                  f":(exclude){NEW}").split("\0")
    for status, path in zip(entries[0::2], entries[1::2]):
        committed = git("show", f"HEAD:{path}") if status == "M" else None
        if status != "M" or git("show", f":{path}") != rewrite_text(path, committed)[0]:
            raise Refused(f"the staged change to {path} ({status}) is not the move's: `git reset --hard` and "
                          "`git clean -fd` and run again")


def for_approval() -> list[tuple[str, int, str, str]]:
    """README.md's and CONTRIBUTING.md's lines the table would rewrite: path, line, old and new text."""
    found = []
    for path in FOR_APPROVAL:
        text = (read(path) if (ROOT / path).exists() else None) or ""
        for number, line in enumerate(text.split("\n"), 1):
            new, done = rewrite_line(path, line)
            if done:
                found.append((path, number, line, new))
    return found


def report() -> tuple[dict[str, list[str]], list[str]]:
    """Step 5: every `blueprint/` outside graph/, by the expected exception that explains it; and those none does."""
    explained: dict[str, list[str]] = {name: [] for name, _, _ in EXPECTED}
    unexplained = []
    written = {path: {new for _old, new in pairs} for path, pairs in SPECIAL.items()}
    for path in tracked():
        if path.startswith("graph/"):
            continue
        text = read(path)
        if text is None or "blueprint/" not in text:
            continue
        keep = kept_lines(path, text) if path.endswith(".py") else set()
        for number, line in enumerate(text.split("\n"), 1):
            if not REMAINING.search(line):
                continue
            where = f"{path}:{number}: {line.strip()[:160]}"
            for name, globs, pattern in EXPECTED:
                if name.startswith("a line written by hand") and line in written.get(path, ()):
                    break
                if name.startswith("a line that names both") and BOTH.search(line):
                    break
                if name.startswith("a test of a base") and number in keep:
                    break
                if (pattern is None and not name.startswith(("a line", "a test")) and matches(path, globs)
                        and (globs is TEXT or path in globs or any(fnmatch.fnmatchcase(path, g) for g in globs))):
                    break
                if pattern is not None and matches(path, globs) and all(
                        pattern.search(line[max(0, m.start() - 200):m.end()]) for m in REMAINING.finditer(line)):
                    break
            else:
                unexplained.append(where)
                continue
            explained[name].append(where)
    return explained, unexplained


def moved() -> bool:
    return (ROOT / NEW / "roadmap").is_dir() and not os.path.lexists(ROOT / OLD)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--base", required=True, help="the commit the run starts from, a full commit id")
    parser.add_argument("--tsv", type=Path, help="also write the files the run rewrites, with their counts and kinds")
    parser.add_argument("--with-root-docs", action="store_true",
                        help="commit the move, then README.md's and CONTRIBUTING.md's approved lines as their "
                             "own commit")
    options = parser.parse_args(argv)
    try:
        if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", options.base):
            raise Refused(f"--base {options.base!r} is no full commit id")
        head = git("rev-parse", "--verify", "HEAD").strip()
        if head != options.base:
            raise Refused(f"HEAD is {head}, not the base {options.base}: check out the base first")
        whole_checkout()
        status = git("status", "--porcelain", "--untracked-files=all", "--ignore-submodules=none").splitlines()
        if moved():
            # The run's own result is staged; anything else, an untracked file or a change not staged, would enter the
            # tree `git add -A` writes.
            if stray := [line[3:] for line in status if line.startswith("??") or line[1:2] != " "]:
                raise Refused(f"the checkout has {len(stray)} untracked or unstaged files besides the move, first "
                              f"{stray[0]}: remove them, or `git reset --hard` and `git clean -fd` and run again")
            staged_is_the_move()
            print(f"already moved: {NEW}/roadmap is there and {OLD}/ is not; the report and the tree follow")
            counts = None
        else:
            if status:
                raise Refused("the checkout is not clean: commit, stash or remove every change and untracked file")
            # Both folders, whatever each holds, as scripts/graph/graph_folder.py refuses them: before the move, a
            # graph/ in its way; after it, a file left under blueprint/.
            if all(os.path.lexists(ROOT / name) for name in (NEW, OLD)):
                raise Refused(f"the checkout has both {NEW}/ and {OLD}/: the graph is in one folder; the move needs "
                              f"{OLD}/ alone, with no {NEW} in its way, and after it everything under {OLD}/ goes "
                              f"into {NEW}/")
            if not (ROOT / OLD / "roadmap").is_dir():
                raise Refused(f"there is no {OLD}/roadmap to move")
            git("mv", OLD, NEW)
            counts = rewrite_all()
    except Refused as refused:
        print(f"error: {refused}", file=sys.stderr)
        return 2
    if counts is not None:
        rewrites = sum(counts.values())
        print(f"moved {OLD}/ to {NEW}/; {rewrites} paths rewritten in {len(counts)} files outside {NEW}/:")
        for path, count in sorted(counts.items()):
            print(f"  {path}: {count} ({kind(path)})")
        if options.tsv:
            rows = [f"{path}\t{count}\t{kind(path)}" for path, count in sorted(counts.items())]
            options.tsv.write_text("path\trewrites\tkind\n" + f"{OLD}/ -> {NEW}/\t(git mv; sub-paths unchanged)\tmove\n"
                                   + "".join(row + "\n" for row in rows), encoding="utf-8")
    try:
        approval = for_approval()
        explained, unexplained = report()
    except Refused as refused:
        print(f"error: {refused}", file=sys.stderr)
        return 2
    if approval:
        print(f"\nFor the maintainer's approval, left as they are ({len(approval)} lines):")
        for path, number, old, new in approval:
            print(f"  {path}:{number}\n    old: {old.strip()}\n    new: {new.strip()}")
    print("\nThe blueprint/ left outside graph/, by why it stays:")
    for name, rows in explained.items():
        print(f"  {name}: {len(rows)}")
        for row in rows:
            print(f"    {row}")
    if unexplained:
        print(f"\nerror: {len(unexplained)} blueprint/ left that no expected exception explains:", file=sys.stderr)
        for row in unexplained:
            print(f"  {row}", file=sys.stderr)
        print("the rewrites are not staged; `git reset --hard` and `git clean -fd` restore the checkout",
              file=sys.stderr)
        return 1
    git("add", "-A")
    print(f"\ntree {git('write-tree').strip()}")
    if options.with_root_docs:
        git("commit", "-q", "-m", MOVE_TITLE)
        for path, number, _old, new in approval:
            lines = (ROOT / path).read_text(encoding="utf-8").split("\n")
            lines[number - 1] = new
            (ROOT / path).write_text("\n".join(lines), encoding="utf-8")
        git("add", "--", *sorted({path for path, _number, _old, _new in approval}))
        git("commit", "-q", "--allow-empty", "-m", ROOT_DOCS_TITLE)
        print(f"tree with {ROOT_DOCS_TITLE!r}: {git('write-tree').strip()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
