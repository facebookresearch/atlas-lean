#!/usr/bin/env python3
"""Merge main into a pull request's head when only bookkeeping files conflict, and resolve those files mechanically.

    python3 scripts/remerge_bookkeeping.py --head REF [--main REF] [--proof FILE] [--json]     dry run
    python3 scripts/remerge_bookkeeping.py --head REF [--main REF] --commit [--branch NAME]    and commit the merge

A pull request that conflicts with main only in shared ledgers waits for its author to merge main again, although
nothing in that conflict needs a person. This script makes that merge. It acts only on a genuine conflict: when `git
merge-tree --write-tree HEAD MAIN` finds none, it does nothing ("no conflict"), since drift is not its job. It resolves
these files, each by its own rule, and refuses every other conflict:

- the Formal-Math ledger, provenance/formal-math-sync.json and provenance/formal-math-sync.d/ (legacy area shards and
  module files): merged row by row, keyed by the row's path, over the whole logical ledger of the merge base, the head
  and main, read and laid out with check_formal_math_sync.py's own functions, so that every row lands in the file the
  checker expects. A row one side changed takes that side; a row the head changed in a conflicting legacy shard moves to
  its module file, as --record-divergence moves the rows it touches, and a shard left empty goes. A row both sides
  changed follows the rule that scripts/bump/bump_branch.py's merge-main applies to one (its merge_both_changed, given
  the row's file at the merge base, on each side and in the merge): every field merged three ways and the two rationales
  combined only where that rule combines them; the row it gives is recorded with the checker's own --record-divergence
  from the merged Lean file's bytes. A row taken from one side that no longer matches the merged file, as the other side
  changed or removed the file, is recorded again from the merged bytes with its rationale and a note, or retired with
  the checker's own --retire. No row is ever dropped. A row both sides changed that the rule leaves to a person, a
  synced row the merged file no longer matches, a row several merge bases disagree on that the sides hold differently,
  or a conflict in the shared metadata (such as the upstream pin), is refused;
- the links files of both layouts (scripts/graph_files.py), each merged row by row, keyed by the row's article id, as a
  three-way merge: a row one side removed and the other left alone goes, and every other row is kept as the side that
  changed it wrote it, in main's order, a row the head adds going where the sync puts a new row, after the row whose
  page's path comes last before its own, read in today's frame. A row both sides changed differently, or one side
  changed and the other removed, is refused;
- scripts/taxonomy.json: its placements (and Mathlib exclusions) merged entry by entry, keyed by module, a new entry
  going where graph_batch.py puts one, in plain string order; any other part of the file only one side changed;
- scripts/wiki-sync.json, regenerated: main's file, then the scoped sync of the merged tree (`sync_wiki.py declarations
  --base MAIN`), which writes the digests of the pull request's own declarations;
- folder pages, blueprint/roadmap/**/README.md, regenerated: Git's merge of the page with each conflicting hunk taken
  from main, then each list item the head added there listed again by the sync's own add_to_listing, beside the folder's
  own pages that its section lists before and after it on the head's page (as the sync places a page among its module's
  pages, where a list runs over one section per module), with that section's title for a section the head opened; except
  an item of a part's copy ("part-N/<page>"), for which that copy is refreshed from the part's own page by its
  with_part_lists, and must then hold the item. Each item must then sit under the heading it has on the head's page, and
  each heading the head added must be on the page. A conflicting hunk whose head side holds anything but list items,
  headings and blank lines, or removes an item main keeps, is refused, and so is anything the sync leaves for an editor:
  an item it appends to a page that is not simple or cannot list, a part list it cannot refresh, or a copied line it
  replaces.

The last two need Autoform, installed as docs/BLUEPRINT.md says; without it such a conflict is refused. Each step is
judged only by the files it writes: what the earlier steps wrote is committed to a scratch commit, never kept, before
the next step runs.

Everything happens in a temporary worktree of the merge, so the checkout it runs in is never changed, and nothing is
ever pushed. Run from an up-to-date checkout of main (never from the pull request's branch, as for
scripts/queue/preflight.py), it never runs the head's code. As a guard against a stale or wrong checkout, it refuses
when its own code differs from main's: its first statements take its folder off the import path and keep it from reading
any cached bytecode, and before it imports anything of that folder (the checker, then scripts/bump/bump_branch.py) it
compares the folder, scripts/, with main's at --main, refusing when a file differs, is missing or is extra; only the
untracked files of __pycache__ folders are left out, as it reads no cached bytecode. The proof records main's tree of
scripts/. A branch's own copy of this script is the head's code and is not bound by that guard. The scripts it runs on
the merge (the checker's --record-divergence and --retire, sync_wiki.py and its folder-page helpers, and the checks
below) are main's, at the commit --main names, copied out of Git into a folder outside the worktree and run on the
worktree as data, each in a child with a scrubbed environment: no token, credential helper, askpass, SSH agent or proxy
setting, a PATH with no folder of the worktree, an empty home, and a Git that reads no user or system configuration and
reaches no network. No Git command on the worktree, its own or a child's, runs a hook, filter, Git LFS or submodule. A
head that changes any file it runs (the modules of main's scripts/ it uses, found by reading their imports, and
mkdocs.yml, whose Markdown extensions the sync loads) or any file that tells Git how to check files out (.gitattributes
at any depth, .lfsconfig, .gitmodules, a submodule) is refused, so that main's copy and the merge's cannot differ, and a
child refuses any import that would load a file of the worktree. With the files resolved it runs, so: main's
check_formal_math_sync.py --base MAIN, card_moves.py check and taxonomy tests, and the installed `autoform check
blueprint`, each skipped when it cannot run here. It does not run `scripts/check.sh`, which runs the checkout's own
scripts and tests: CI runs it on the pushed head. --proof writes the mechanical proof as JSON: the merge's tree compared
with Git's own merge of the head and main, identical outside the resolved files, every one of them a bookkeeping file,
and for each resolved file the rows of each side and of the result, what came from where, and what was recorded again;
with the files it ran, as main has them. --commit creates the merge commit, with the head and main as its parents and
the author and committer of the environment's Git configuration, on a local branch (remerge/<head> by default), only
when every check passes. Pushed, the merge is a new head: it needs the approval that CONTRIBUTING.md (How PRs merge)
requires of any head, and the proof file is the evidence for that review.

Exit status: 0 resolved (and committed with --commit), every check passing; 1 an error; 2 refused, with the conflicting
paths listed; 3 no conflict, nothing to do; 4 resolved, but a check failed, so nothing was committed.
"""
import os, sys  # noqa: E401  (first, before any other import: see below)

# Before any other import, this process takes its own folder, which `python3 scripts/remerge_bookkeeping.py` puts first
# on the import path, off that path: nothing of that folder is imported until own_code_check has compared it with
# main's (see main), and a module of it named like a standard one (random.py, hashlib.py) is never loaded in that one's
# place. It writes no bytecode, and reads none but the interpreter's own: every module imported from here on looks for
# its cached bytecode in an empty folder of its own, never in a __pycache__ folder beside its source, where a tracked or
# stray file would otherwise be loaded in place of the source. (No `from __future__` import: it would load __future__
# before this.)
OWN_FOLDER = os.path.dirname(os.path.realpath(__file__))
sys.path[:] = [entry for entry in sys.path if os.path.realpath(entry or os.curdir) != OWN_FOLDER]
sys.dont_write_bytecode = True
import tempfile  # noqa: E402

sys.pycache_prefix = tempfile.mkdtemp(prefix="remerge-bookkeeping-bytecode-")
import argparse  # noqa: E402
import ast  # noqa: E402
import atexit  # noqa: E402
import hashlib  # noqa: E402
import importlib  # noqa: E402
import importlib.abc  # noqa: E402
import importlib.machinery  # noqa: E402
import importlib.util  # noqa: E402
import json  # noqa: E402
import re  # noqa: E402
import shutil  # noqa: E402
import subprocess  # noqa: E402
import types  # noqa: E402
from dataclasses import dataclass, field  # noqa: E402
from pathlib import Path, PurePosixPath  # noqa: E402
from urllib.parse import unquote  # noqa: E402

atexit.register(shutil.rmtree, sys.pycache_prefix, ignore_errors=True)

HERE = Path(OWN_FOLDER)  # this script's folder, its checkout's scripts/
ROOT = HERE.parent
# The checker, the ledger's one reader and writer, and the paths it gives, set by load_scripts once own_code_check has
# passed.
fms: types.ModuleType = None  # type: ignore[assignment]
# Where the graph's shared records are (graph_files): the links files of both layouts, and their rows' frames.
gf: types.ModuleType = None  # type: ignore[assignment]
LEDGER: Path = None  # type: ignore[assignment]
LEDGER_FILE = LEDGER_DIR = ""
TAXONOMY = "scripts/taxonomy.json"
WIKI_SYNC = "scripts/wiki-sync.json"
FOLDER_PAGE = re.compile(r"blueprint/roadmap/(?:[^/]+/)*README\.md")
# The members of scripts/taxonomy.json merged entry by entry: objects written one entry a line, keyed by module.
KEYED_MEMBERS = ("placements", "mathlib_exclusions")
# What git merge-tree may report on a path this script resolves; any other conflict (a rename, a file against a
# directory, a mode) is refused.
MERGEABLE = ("Auto-merging", "CONFLICT (contents)", "CONFLICT (modify/delete)")
# The identity of the temporary commits the checks run on; --commit makes its own with the environment's identity.
SCRATCH_IDENTITY = {"GIT_AUTHOR_NAME": "remerge-bookkeeping", "GIT_AUTHOR_EMAIL": "remerge-bookkeeping@localhost",
                    "GIT_COMMITTER_NAME": "remerge-bookkeeping", "GIT_COMMITTER_EMAIL": "remerge-bookkeeping@localhost",
                    "GIT_AUTHOR_DATE": "@0 +0000", "GIT_COMMITTER_DATE": "@0 +0000"}
EXIT_RESOLVED, EXIT_ERROR, EXIT_REFUSED, EXIT_CLEAN, EXIT_CHECKS = 0, 1, 2, 3, 4
OUTPUT_TAIL = 40  # lines of a check's output kept in the report
# The code this script runs on the merge, always main's (see Sandbox): these entry points of main's scripts/, every
# module of main's scripts/ they import, found by reading their sources, and the site configuration, whose Markdown
# extensions the sync and Autoform load by name.
PINNED_ENTRIES = ("check_formal_math_sync", "sync_wiki", "card_moves", "test_blueprint_taxonomy")
SITE_CONFIG = "mkdocs.yml"
# What a child's environment keeps of this one (see child_env), and the Git settings it overrides.
ENV_KEPT = ("PATH", "LANG", "LANGUAGE", "TZ", "TMPDIR")
# The Git settings of every Git command that checks out, reads or stages the worktree, this script's or a child's: no
# hook, file-system monitor or submodule, and (see git_overrides) no filter, so that nothing a repository or a system
# configures runs on the merge's files; a child's Git also has no credential helper, askpass or SSH.
WORKTREE_GIT = {"core.hooksPath": os.devnull, "core.fsmonitor": "false", "submodule.recurse": "false"}
# Every Git command of this script runs no hook (such as reference-transaction) or file-system monitor, which even
# plumbing on two trees can start.
PLUMBING_GIT = ["-c", f"core.hooksPath={os.devnull}", "-c", "core.fsmonitor=false"]
CHILD_GIT = {"credential.helper": "", "core.askPass": "", "core.sshCommand": "false"}
FILTER_KEYS = ("process", "smudge", "clean")
# Files that tell Git how to check the tree out, at any depth for attributes: a head that changes one is refused, as one
# that changes code this script runs (see git_settings).
GIT_SETTINGS_ROOT = (".lfsconfig", ".gitmodules")
GRAPH_CHECK_EXCLUDES = ("v1", "Atlas")  # what CI's `check the graph` leaves out of its checkout


class Refusal(Exception):
    """A conflict this script must not resolve; its message says why."""


class GitError(RuntimeError):
    """A git command failed; its message is git's."""


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class Repo:
    """Git in one repository. Plain, it reads and writes objects and refs through plumbing only and touches no working
    tree, with the operator's environment (a partial clone fetches what it lacks), but no hook or file-system monitor
    (PLUMBING_GIT). Guarded (see guarded), it is the Git of every command that touches the worktree."""

    def __init__(self, root: Path, guard: tuple[list[str], dict[str, str]] | None = None) -> None:
        self.root = root
        self.options, self.env = guard or (PLUMBING_GIT, dict(os.environ))

    def run(self, *args: str, data: bytes | None = None, env: dict[str, str] | None = None,
            ok: tuple[int, ...] = (0,)) -> tuple[int, bytes]:
        result = subprocess.run(["git", *self.options, "-C", str(self.root), *args], input=data, capture_output=True,
                                env={**self.env, **(env or {})}, check=False)
        if result.returncode not in ok:
            raise GitError(f"git {' '.join(args[:3])}: " + (result.stderr.decode("utf-8", "replace").strip()
                                                             or f"exit {result.returncode}"))
        return result.returncode, result.stdout

    def text(self, *args: str, **kwargs) -> str:
        return self.run(*args, **kwargs)[1].decode("utf-8").strip()

    def commit(self, revision: str) -> str:
        return self.text("rev-parse", "--verify", "--end-of-options", f"{revision}^{{commit}}")

    def blobs(self, oids: list[str]) -> list[bytes]:
        found = fms.git_blobs(self.root, oids) if oids else []
        if found is None or any(blob is None for blob in found):
            raise GitError("git cat-file: cannot read a blob")
        return found

    def entries(self, tree: str, *paths: str) -> dict[str, tuple[str, str]]:
        """Each file at or below *paths* in *tree*: its mode and blob, by its path."""
        _, out = self.run("ls-tree", "-r", "-z", "--full-tree", tree, "--", *paths)
        found = {}
        for record in out.split(b"\0"):
            if record:
                meta, name = record.split(b"\t", 1)
                mode, kind, oid = meta.decode("ascii").split()
                if kind == "blob":
                    found[os.fsdecode(name)] = (mode, oid)
        return found

    def hash_blob(self, data: bytes) -> str:
        return self.text("hash-object", "-w", "--stdin", data=data)


@dataclass
class Merge:
    """What git merge-tree --write-tree says of merging main into the head."""
    tree: str
    conflicts: dict[str, dict[int, tuple[str, str]]] = field(default_factory=dict)  # path -> stage -> (mode, blob)
    messages: list[tuple[list[str], str, str]] = field(default_factory=list)  # (paths, type, message)


def merge_tree(repo: Repo, head: str, main: str) -> Merge:
    """Git's own merge of *main* into *head*, as a tree written with conflict markers, its conflicted paths' stages
    (1 the merge base, 2 the head, 3 main) and its messages; `conflicts` is empty on a clean merge."""
    code, out = repo.run("merge-tree", "--write-tree", "-z", "--messages", head, main, ok=(0, 1))
    tokens = out.split(b"\0")
    merge = Merge(tokens[0].decode("ascii"))
    if code == 0:
        return merge
    i = 1
    while i < len(tokens) and tokens[i]:
        meta, name = tokens[i].split(b"\t", 1)
        mode, oid, stage = meta.decode("ascii").split()
        merge.conflicts.setdefault(os.fsdecode(name), {})[int(stage)] = (mode, oid)
        i += 1
    i += 1
    while i + 2 < len(tokens) and tokens[i]:
        count = int(tokens[i])
        paths = [os.fsdecode(token) for token in tokens[i + 1:i + 1 + count]]
        merge.messages.append((paths, tokens[i + 1 + count].decode("utf-8", "replace"),
                               tokens[i + 2 + count].decode("utf-8", "replace").strip()))
        i += 3 + count
    if not merge.conflicts:  # exit 1 without a conflicted path: a conflict of another kind
        merge.conflicts = {path: {} for paths, kind, _ in merge.messages if kind.startswith("CONFLICT")
                           for path in paths}
    return merge


def kind_of(path: str) -> str | None:
    """Which bookkeeping file *path* is, or None for any other file."""
    if path == LEDGER_FILE or (path.startswith(LEDGER_DIR) and path.endswith(".json")):
        return "provenance"
    if gf.ROWS.fullmatch(path):
        return "links"
    if path == TAXONOMY:
        return "taxonomy"
    if path == WIKI_SYNC:
        return "wiki-sync"
    if FOLDER_PAGE.fullmatch(path):
        return "folder-page"
    return None


# ---------------------------------------------------------------------------------------------------------------
# The Formal-Math ledger

@dataclass
class LedgerPlan:
    """The ledger's resolution: the files to write (None: delete), the rows to record again, and the evidence."""
    writes: dict[str, str | None]
    rerecord: dict[str, tuple[str, str]]  # path -> (rationale, backport)
    report: dict
    differing: set[str]  # the rows the head and main do not hold alike


def ledger_at(repo: Repo, revision: str) -> tuple[dict, set[str]]:
    """The logical ledger at *revision*, read by the checker's own load_revision, and the paths whose rows live in
    their module files there."""
    manifest, problems = fms.load_revision(repo.root, revision)
    if manifest is None or problems:
        raise Refusal(f"cannot read the Formal-Math ledger at {revision[:12]}: {'; '.join(problems) or 'none there'}")
    if manifest["schema_version"] != fms.SHARDED_SCHEMA_VERSION:
        raise Refusal(f"the Formal-Math ledger at {revision[:12]} is not in the sharded layout; merge it by hand")
    files = {Path(path) for path in repo.entries(revision, LEDGER_DIR)}
    return manifest, fms.module_rows(LEDGER, manifest, files)


def three_way(base: object, head: object, main: object, *others: object) -> tuple[str, object]:
    """The side a three-way merge takes: ("same", value), ("head", value), ("main", value), or ("conflict", None).
    With several merge bases (*others* after *base*) that disagree, only Git's own virtual merge base, which it does not
    show, could say which side changed the value: ("bases disagree", None), unless both sides hold the same."""
    if head == main:
        return "same", head
    if any(other != base for other in others):
        return "bases disagree", None
    if head == base:
        return "main", main
    if main == base:
        return "head", head
    return "conflict", None


def bump_rules() -> types.ModuleType:
    """scripts/bump/bump_branch.py, beside this script: the rule for a ledger row both sides changed that merging main
    into a bump branch follows (merge_both_changed), so that both tools resolve such a row alike. Loaded only here,
    in this process, where it reads nothing but the rows and files it is given."""
    if "remerge_bump_rules" not in sys.modules:
        spec = importlib.util.spec_from_file_location("remerge_bump_rules", HERE / "bump" / "bump_branch.py")
        module = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = module
        try:
            spec.loader.exec_module(module)
        finally:
            off_the_import_path()  # bump_branch.py puts scripts/ there
    return sys.modules["remerge_bump_rules"]


def both_changed_row(repo: Repo, path: str, rows: tuple[dict | None, dict, dict], bases: list[str], head: str,
                     main: str, merged: str) -> tuple[dict | None, str | None]:
    """A row both sides changed, merged by bump_branch.merge_both_changed: (row, None), or (None, the problem a person
    must settle). Its file comes in the versions that rule reads: the merge's (Git's own merge, which is also the file
    as merged automatically, as a conflict in it is refused), the head's, main's and the merge base's."""
    def blob(revision: str) -> bytes | None:
        entry = repo.entries(revision, path).get(path)
        return repo.blobs([entry[1]])[0] if entry else None

    old = [blob(base) for base in bases]
    if any(other != old[0] for other in old[1:]):
        return None, "the merge bases disagree on its file"
    files = {"staged": blob(merged), "ours": blob(head), "theirs": blob(main), "base": old[0]}
    if files["staged"] is None:
        return None, "both sides diverged its row, but the merge has no such file"
    files["auto"] = files["staged"] if None not in (files["base"], files["ours"], files["theirs"]) else None
    row, _, problem = bump_rules().merge_both_changed(path, *rows, lambda _path: files)
    # The rule speaks of a bump branch and main; here the branch is the pull request's head.
    return (None, problem.replace("bump", "head")) if problem else (row, None)


ROW_LINE = re.compile(r"    (\{.*\})(,?)")


def canonical(row: object) -> str:
    return json.dumps(row, sort_keys=True, ensure_ascii=False)


def written_lines(documents: list[bytes]) -> dict[str, str]:
    """Each ledger row found in *documents*, as written there (not every writer orders its keys as dump_manifest does),
    by its canonical JSON."""
    found: dict[str, str] = {}
    for data in documents:
        for line in data.decode("utf-8", "replace").split("\n"):
            match = ROW_LINE.fullmatch(line)
            if match:
                try:
                    found.setdefault(canonical(json.loads(match.group(1))), match.group(1))
                except ValueError:
                    pass
    return found


def keep_lines(text: str, lines: dict[str, str]) -> str:
    """A ledger file as dump_manifest writes it, each row in the bytes a side already wrote it in, if any."""
    def line(match: re.Match) -> str:
        return "    " + lines.get(canonical(json.loads(match.group(1))), match.group(1)) + match.group(2)
    return "\n".join(ROW_LINE.sub(line, row) if ROW_LINE.fullmatch(row) else row for row in text.split("\n"))


def same_json(data: bytes | None, text: str) -> bool:
    """Whether a file's bytes hold the same JSON as *text*."""
    if data is None:
        return False
    try:
        return json.loads(data) == json.loads(text)
    except ValueError:
        return False


def plan_ledger(repo: Repo, bases: list[str], head: str, main: str, merge: Merge,
                conflicted: list[str]) -> LedgerPlan:
    """Merge the ledgers of the merge *bases*, *head* and *main* row by row and lay the result out as the checker
    would. With several merge bases (criss-cross merges), a row they disagree on is refused unless both sides hold it
    alike."""
    base_ledgers = [ledger_at(repo, base)[0] for base in bases]
    (head_ledger, head_modules), (main_ledger, main_modules) = ledger_at(repo, head), ledger_at(repo, main)
    header = {}
    for key in sorted({*head_ledger, *main_ledger, *(key for ledger in base_ledgers for key in ledger)} - {"rows"}):
        side, value = three_way(base_ledgers[0].get(key), head_ledger.get(key), main_ledger.get(key),
                                *(ledger.get(key) for ledger in base_ledgers[1:]))
        if side == "bases disagree":
            raise Refusal(f"the merge bases disagree on the ledger's {key!r}; merge it by hand")
        if side == "conflict":
            raise Refusal(f"both sides changed the ledger's {key!r}; that is a sync, not bookkeeping")
        if value is not None:
            header[key] = value
    base_rows = [{row["path"]: row for row in ledger["rows"]} for ledger in base_ledgers]
    rows = {"base": {path: row for table in reversed(base_rows) for path, row in table.items()},
            "head": {row["path"]: row for row in head_ledger["rows"]},
            "main": {row["path"]: row for row in main_ledger["rows"]}}
    merged: dict[str, dict] = {}
    taken: dict[str, list[str]] = {"head": [], "main": [], "same": []}
    rerecord: dict[str, tuple[str, str]] = {}
    expected: dict[str, dict] = {}
    for path in sorted(set().union(*rows.values())):
        b, h, m = (rows[name].get(path) for name in ("base", "head", "main"))
        if h is None and m is None:  # only a merge base has it: neither side has a record to keep
            continue
        if h is None or m is None:  # a side without the row never drops it: the checker forbids dropping a row
            merged[path] = h if m is None else m
            taken["head" if m is None else "main"].append(path)
            continue
        side, row = three_way(base_rows[0].get(path), h, m, *(table.get(path) for table in base_rows[1:]))
        if side == "bases disagree":
            raise Refusal(f"{path}: the merge bases disagree on its ledger row and the sides hold different rows; "
                          "merge it by hand")
        if side != "conflict":
            merged[path] = row
            taken[side].append(path)
            continue
        row, problem = both_changed_row(repo, path, (base_rows[0].get(path), h, m), bases, head, main, merge.tree)
        if problem:
            raise Refusal(f"{path}: both sides changed its ledger row, and {problem}; merge it by hand")
        # Recorded again by the checker's own --record-divergence, with the rationale and backport the rule gives; the
        # proof checks that the recorded row is the rule's row, field for field.
        rerecord[path] = (row["rationale"], row["backport"])
        expected[path] = row
        merged[path] = m  # the checker's --record-divergence keeps its upstream fields, as main has them
    modules = head_modules | main_modules  # no row ever leaves its module file
    conflicted_shards = {path for path in conflicted if path != LEDGER_FILE and not path.endswith(".lean.json")}
    # A row the head changed (or added) in a conflicting legacy shard goes to its module file, as the checker's
    # writers move every row they touch; the other rows stay where both sides keep them.
    moving = {path for path in taken["head"] if path not in modules
              and fms.shard_path(LEDGER, path).as_posix() in conflicted_shards}
    manifest = {**header, "rows": [merged[path] for path in sorted(merged)]}
    try:
        placed = fms.placed_modules(LEDGER, manifest, modules, moving)
        documents = {path.as_posix(): text for path, text in fms.manifest_documents(LEDGER, manifest, placed).items()}
        fms.parse_manifest(LEDGER, documents[LEDGER_FILE],
                           {Path(path): text for path, text in documents.items() if path != LEDGER_FILE})
    except ValueError as error:
        raise Refusal(f"the merged ledger cannot be laid out: {error}") from error
    present = repo.entries(merge.tree, LEDGER_FILE, LEDGER_DIR)
    contents = dict(zip(present, repo.blobs([oid for _, oid in present.values()]), strict=True))
    stages = [repo.blobs([oid])[0] for path in conflicted for _, oid in merge.conflicts.get(path, {}).values()]
    lines = written_lines([*contents.values(), *stages])
    writes: dict[str, str | None] = {}
    for path, text in documents.items():
        text = text if path == LEDGER_FILE else keep_lines(text, lines)
        if not same_json(contents.get(path), text):  # a file whose rows stay keeps its bytes, however written
            writes[path] = text
    writes.update({path: None for path in present if path not in documents})
    # Every file the resolution writes is a conflicted one or the shard or module file of a row it merged; any other
    # file is Git's clean merge, which the row merge must agree with.
    involved = set(rerecord) | moving
    for path in conflicted:
        for stage in merge.conflicts.get(path, {}).values():
            try:
                involved |= {row["path"] for row in json.loads(repo.blobs([stage[1]])[0]).get("rows", [])}
            except (ValueError, AttributeError, TypeError):
                pass
    allowed = set(conflicted) | {home(LEDGER, path).as_posix() for path in involved
                                 for home in (fms.shard_path, fms.module_path)}
    if stray := sorted(set(writes) - allowed):
        raise Refusal("the row-by-row merge of the ledger disagrees with Git's clean merge of "
                      f"{', '.join(stray)}; merge it by hand")
    counts = {name: len(table) for name, table in rows.items()}
    report = {
        "rows": {**counts, "result": len(merged)},
        "rows_from_head": taken["head"],
        "rows_from_main": len(taken["main"]),
        "rows_unchanged_or_equal": len(taken["same"]),
        "moved_to_module_files": sorted(placed & moving),
        "merged_by_the_bump_rule": [{"path": path, "row": row} for path, row in sorted(expected.items())],
        "rerecorded": [{"path": path, "rationale": rationale, "backport": backport,
                        "head_published_sha256": rows["head"][path]["published_sha256"],
                        "main_published_sha256": rows["main"][path]["published_sha256"]}
                       for path, (rationale, backport) in sorted(rerecord.items())],
        "files": [{"path": path, "change": "deleted" if text is None else "written",
                   "conflicted": path in conflicted} for path, text in sorted(writes.items())],
    }
    differing = {path for path in set(rows["head"]) | set(rows["main"])
                 if rows["head"].get(path) != rows["main"].get(path)}
    return LedgerPlan(writes, rerecord, report, differing)


def ledger_proof(repo: Repo, head: str, main: str, tree: str, rerecord: dict[str, tuple[str, str]],
                 retired: set[str] = frozenset(), expected: dict[str, dict] | None = None) -> dict:
    """Check the final ledger against both sides: every row of either is there, each as one side has it, recorded
    again from the bytes of the file in the final tree, or retired as that tree has no such file, keeping a side's
    provenance fields; and a row both sides changed is the row bump_branch's rule gave, field for field."""
    final, _ = ledger_at(repo, tree)
    sides = {name: {row["path"]: row for row in ledger_at(repo, revision)[0]["rows"]}
             for name, revision in (("head", head), ("main", main))}
    result = {row["path"]: row for row in final["rows"]}
    dropped = sorted((set(sides["head"]) | set(sides["main"])) - set(result))
    foreign = sorted(set(result) - set(sides["head"]) - set(sides["main"]))
    unexplained, rerecorded = [], []
    for path, row in sorted(result.items()):
        reference = sides["main"].get(path) or sides["head"].get(path) or {}  # whose provenance fields the row keeps
        if path in rerecord:
            lean = repo.entries(tree, path).get(path)
            data = repo.blobs([lean[1]])[0] if lean else None
            fine = (data is not None and row.get("disposition") == "diverged"
                    and row.get("published_sha256") == sha256(data)
                    and row.get("rationale") == rerecord[path][0] and row.get("backport") == rerecord[path][1]
                    and all(row.get(k) == reference.get(k) for k in ("upstream_sha256", "upstream_commit"))
                    and (path not in (expected or {}) or row == expected[path]))
            rerecorded.append({"path": path, "published_sha256": row.get("published_sha256"), "matches_file": fine})
            if not fine:
                unexplained.append(path)
        elif path in retired:
            if (row.get("disposition") != "retired" or repo.entries(tree, path)
                    or any(row.get(k) != reference.get(k) for k in ("published_sha256", "upstream_sha256",
                                                                    "upstream_commit"))):
                unexplained.append(path)
        elif row != sides["head"].get(path) and row != sides["main"].get(path):
            unexplained.append(path)
    return {"rows": {"head": len(sides["head"]), "main": len(sides["main"]), "result": len(result)},
            "dropped": dropped, "foreign": foreign, "unexplained": unexplained, "rerecorded": rerecorded,
            "ok": not (dropped or foreign or unexplained)}


# ---------------------------------------------------------------------------------------------------------------
# Links files

def links_rows(text: str, name: str) -> list[tuple[str, str, dict]]:
    """A links file's rows, one JSON object a line, each with its key (its article id), its line as written and its
    object in today's frame (graph_files.canonical), the links file being *name*, either layout's."""
    if "\r" in text:
        raise Refusal(f"{name}: a links file with carriage returns; merge it by hand")
    rows, keys = [], set()
    for line in text.split("\n"):
        if not line.strip():
            continue
        try:
            row = json.loads(line)
        except ValueError as error:
            raise Refusal(f"{name}: a line that is not JSON: {line[:80]}") from error
        if not isinstance(row, dict):
            raise Refusal(f"{name}: a line that is not a JSON object: {line[:80]}")
        try:
            row = gf.canonical(row, name)
        except gf.LayoutError as error:
            raise Refusal(f"{error}; merge it by hand") from None
        key = (row["id"] if isinstance(row.get("id"), str)
               else "subject " + json.dumps(row.get("subject"), sort_keys=True))
        if key in keys:
            raise Refusal(f"{name}: two rows with the key {key}")
        keys.add(key)
        rows.append((key, line, row))
    return rows


def page_order(row: dict) -> tuple[str, ...] | None:
    """Where a row, in today's frame, goes among the others, as the sync orders them (row_order): by its page's path,
    folder by folder."""
    subject = row.get("subject")
    uri = subject[0].get("uri") if isinstance(subject, list) and subject and isinstance(subject[0], dict) else None
    if not isinstance(uri, str) or not uri:
        return None
    path = re.sub(r"^(?:\.\./)*(?:roadmap/)?", "", unquote(uri.split("#", 1)[0]))
    return PurePosixPath(path).parts


def merge_links(name: str, base: str | None, head: str | None, main: str | None) -> tuple[str, dict]:
    """A links file merged row by row by article id: main's rows in main's order, with the head's changes."""
    if head is None or main is None:
        raise Refusal(f"{name}: one side deleted the links file; merge it by hand")
    old, ours, theirs = (links_rows(text or "", name) for text in (base, head, main))
    old_by, ours_by, theirs_by = ({key: line for key, line, _ in rows} for rows in (old, ours, theirs))
    counts = {"head_added": 0, "head_changed": 0, "head_removed": 0, "main_added": 0, "main_changed": 0,
              "main_removed": 0}
    for side, table in (("head", ours_by), ("main", theirs_by)):
        counts[f"{side}_added"] = len(set(table) - set(old_by))
        counts[f"{side}_removed"] = len(set(old_by) - set(table))
        counts[f"{side}_changed"] = sum(1 for key in set(table) & set(old_by) if table[key] != old_by[key])
    result = [(key, line, row) for key, line, row in theirs]
    ours_rows = {key: row for key, _, row in ours}
    for key in sorted(set(old_by) | set(ours_by) | set(theirs_by)):
        b, h, m = old_by.get(key), ours_by.get(key), theirs_by.get(key)
        side, _ = three_way(b, h, m)
        if side == "conflict":
            what = "removed it" if h is None or m is None else "changed it differently"
            raise Refusal(f"{name}: both sides changed the row {key} (one {what}); merge it by hand")
        if side != "head":
            continue
        if h is None:
            result = [entry for entry in result if entry[0] != key]
        elif m is not None:  # the head's line and the row it holds, which places the rows the head adds after it
            result = [(k, h, ours_rows[key]) if k == key else (k, line, row) for k, line, row in result]
    added = [(key, line, row) for key, line, row in ours if key not in old_by and key not in theirs_by]
    head_keys = [key for key, _, _ in ours]
    for key, line, row in added:
        order = page_order(row)
        keyed = [(page_order(other), number) for number, (_, _, other) in enumerate(result)]
        if order is not None:
            at = max(((other, number) for other, number in keyed if other is not None and other < order),
                     default=(None, -1))[1]
        else:  # after the row the head puts before it, as Git would
            before = head_keys[:head_keys.index(key)]
            present = [number for number, (other, _, _) in enumerate(result) if other in before]
            at = max(present, default=-1)
        result.insert(at + 1, (key, line, row))
    expected = (set(theirs_by) | set(ours_by)) - (set(old_by) - set(ours_by)) - (set(old_by) - set(theirs_by))
    if {key for key, _, _ in result} != expected or len(result) != len(expected):
        raise Refusal(f"{name}: the row-by-row merge lost or repeated a row (internal error)")
    ends = main.endswith("\n") or not main
    text = "\n".join(line for _, line, _ in result) + ("\n" if ends and result else "")
    return text, {"rows": {"base": len(old), "head": len(ours), "main": len(theirs), "result": len(result)}, **counts}


# ---------------------------------------------------------------------------------------------------------------
# The taxonomy

MEMBER = re.compile(r' "((?:[^"\\]|\\.)*)": ')
ENTRY = re.compile(r'  "((?:[^"\\]|\\.)*)": ')


def members(text: str, name: str) -> list[tuple[str, list[str]]]:
    """The top-level members of scripts/taxonomy.json, each with its lines, without the comma that ends them."""
    lines = text.split("\n")
    if not lines or lines[0] != "{" or "}" not in lines:
        raise Refusal(f"{name}: not laid out as the taxonomy is; merge it by hand")
    end = len(lines) - 1 - lines[::-1].index("}")
    found: list[tuple[str, list[str]]] = []
    for line in lines[1:end]:
        start = MEMBER.match(line)
        if start:
            found.append((json.loads(f'"{start.group(1)}"'), [line]))
        elif found:
            found[-1][1].append(line)
        else:
            raise Refusal(f"{name}: not laid out as the taxonomy is; merge it by hand")
    for _, chunk in found[:-1]:
        if not chunk[-1].endswith(","):
            raise Refusal(f"{name}: not laid out as the taxonomy is; merge it by hand")
        chunk[-1] = chunk[-1][:-1]
    return found


def entries(chunk: list[str], name: str) -> list[tuple[str, list[str]]]:
    """A keyed member's entries, one or more lines each (a hand edit may leave several), without their commas."""
    body, found, start = chunk[1:-1], [], 0
    while start < len(body):
        if not ENTRY.match(body[start]):
            raise Refusal(f"{name}: not an entry: {body[start][:80]}")
        for stop in range(start, len(body)):
            lines = body[start:stop + 1]
            text = "\n".join(lines)
            try:
                entry = json.loads("{" + (text[:-1] if text.endswith(",") else text) + "}")
            except ValueError:
                continue
            if len(entry) == 1:
                if lines[-1].endswith(","):
                    lines = lines[:-1] + [lines[-1][:-1]]
                found.append((next(iter(entry)), lines))
                start = stop + 1
                break
        else:
            raise Refusal(f"{name}: an entry that does not end: {body[start][:80]}")
    return found


def entry_value(key: str, lines: list[str]) -> object:
    return json.loads("{" + "\n".join(lines) + "}")[key]


def merge_keyed(member: str, base: list[str] | None, head: list[str], main: list[str]) -> tuple[list[str], dict]:
    """A keyed member merged entry by entry: main's entries, with the head's changes, a new entry going right after the
    entry whose key comes last before its own in plain string order, as graph_batch.edit_placements puts one."""
    name = f"{TAXONOMY} {member}"
    old, ours, theirs = ({key: (lines, entry_value(key, lines)) for key, lines in entries(chunk, name)} if chunk
                         else {} for chunk in (base, head, main))
    result = [(key, lines) for key, (lines, _) in theirs.items()]
    expected = {key: value for key, (_, value) in theirs.items()}
    counts = {"head_added": 0, "head_changed": 0, "head_removed": 0}
    for key in sorted(set(old) | set(ours) | set(theirs)):
        b, h, m = (table[key][1] if key in table else None for table in (old, ours, theirs))
        side, _ = three_way(b, h, m)
        if side == "conflict":
            raise Refusal(f"{TAXONOMY}: both sides changed the {member} entry {key!r}; merge it by hand")
        if side != "head":
            continue
        if key not in ours:
            result = [entry for entry in result if entry[0] != key]
            expected.pop(key)
            counts["head_removed"] += 1
        elif key in theirs:
            result = [(other, ours[key][0] if other == key else lines) for other, lines in result]
            expected[key] = h
            counts["head_changed"] += 1
        else:
            at = max(((other, number) for number, (other, _) in enumerate(result) if other < key),
                     default=(None, -1))[1]
            result.insert(at + 1, (key, ours[key][0]))
            expected[key] = h
            counts["head_added"] += 1
    got = {key: entry_value(key, lines) for key, lines in result}
    if got != expected or len(got) != len(result):
        raise Refusal(f"{TAXONOMY}: the merge of {member} lost or changed an entry (internal error)")
    lines = [line for number, (_, chunk) in enumerate(result)
             for line in chunk[:-1] + [chunk[-1] + ("," if number < len(result) - 1 else "")]]
    return [main[0], *lines, main[-1]], {"entries": {"base": len(old), "head": len(ours), "main": len(theirs),
                                                     "result": len(result)}, **counts}


def merge_taxonomy(base: str | None, head: str | None, main: str | None) -> tuple[str, dict]:
    """scripts/taxonomy.json merged: its keyed members entry by entry, any other member only if one side changed it."""
    if head is None or main is None:
        raise Refusal(f"{TAXONOMY}: one side deleted it; merge it by hand")
    old, ours, theirs = (dict(members(text, TAXONOMY)) if text else {} for text in (base, head, main))
    order = [key for key, _ in members(main, TAXONOMY)] + [key for key in ours if key not in theirs]
    merged: dict[str, list[str]] = {}
    report: dict = {}
    for key in order:
        b, h, m = old.get(key), ours.get(key), theirs.get(key)
        if key in KEYED_MEMBERS and all(chunk is None or (len(chunk) > 1 and chunk[0].endswith("{"))
                                        for chunk in (b, h, m)) and h is not None and m is not None:
            merged[key], report[key] = merge_keyed(key, b, h, m)
            continue
        side, chunk = three_way(b, h, m)
        if side == "conflict":
            raise Refusal(f"{TAXONOMY}: both sides changed its {key!r}; merge it by hand")
        if chunk is not None:
            merged[key] = chunk
            report.setdefault("members_from_head", []).extend([key] if side == "head" else [])
    keys = list(merged)
    text = "\n".join(["{", *(line for number, key in enumerate(keys) for line in
                             merged[key][:-1] + [merged[key][-1] + ("," if number < len(keys) - 1 else "")]), "}"])
    text += main[main.rindex("}") + 1:]
    expected_keys = set(merged)
    try:
        parsed = json.loads(text)
    except ValueError as error:
        raise Refusal(f"{TAXONOMY}: the merge is not JSON (internal error): {error}") from error
    if set(parsed) != expected_keys:
        raise Refusal(f"{TAXONOMY}: the merge lost a member (internal error)")
    return text, report


# ---------------------------------------------------------------------------------------------------------------
# Folder pages

HUNK = re.compile(r"^<{7}(?: [^\n]*)?\n(.*?)^\|{7}(?: [^\n]*)?\n(.*?)^={7}\n(.*?)^>{7}(?: [^\n]*)?\n", re.S | re.M)
LIST_ITEM = re.compile(r"- \[[^\n]*\]\([^()\s]+\)[^\n]*")
HEADING = re.compile(r"#{1,6} \S[^\n]*")
# What the folder-page regeneration may report for an item and still count as mechanical.
LISTED = ("listed", "already listed", "regenerated as a part list")


def merge_file(repo: Repo, base: bytes, head: bytes, main: bytes, *options: str) -> str:
    """git merge-file of the head and main over the base, printed (conflicts are not an error here)."""
    with tempfile.TemporaryDirectory() as temp:
        names = []
        for label, data in (("head", head), ("base", base), ("main", main)):
            path = Path(temp) / label
            path.write_bytes(data)
            names.append(str(path))
        _, out = repo.run("merge-file", "-p", *options, "-L", "head", "-L", "base", "-L", "main", *names,
                             ok=tuple(range(0, 128)))
    return out.decode("utf-8")


def plan_folder_page(repo: Repo, path: str, stages: dict[int, tuple[str, str]]) -> dict:
    """A folder page's job for the regeneration: Git's merge with each conflicting hunk taken from main, and the list
    items the head adds in those hunks, to be listed again by the sync. Refuses a hunk the sync could not regenerate."""
    if 2 not in stages or 3 not in stages:
        raise Refusal(f"{path}: one side deleted the folder page; merge it by hand")
    base, head, main = (repo.blobs([stages[n][1]])[0] if n in stages else b"" for n in (1, 2, 3))
    if any(b"\r" in data for data in (base, head, main)):
        raise Refusal(f"{path}: a folder page with carriage returns; merge it by hand")
    diff3 = merge_file(repo, base, head, main, "--diff3")
    added, headings = [], []
    hunks = HUNK.findall(diff3)
    if len(re.findall(r"^<{7} head$", diff3, re.M)) != len(hunks):
        raise Refusal(f"{path}: cannot read Git's conflict hunks; merge it by hand")
    for ours, old, theirs in hunks:
        ours_lines, old_lines, theirs_lines = (part.splitlines() for part in (ours, old, theirs))
        for line in set(ours_lines) ^ set(old_lines):
            if line.strip() and not LIST_ITEM.fullmatch(line) and not (HEADING.fullmatch(line) and line in ours_lines):
                raise Refusal(f"{path}: the head's side of a conflicting hunk holds more than list items: {line[:80]}")
        for line in old_lines:
            if line not in ours_lines and line in theirs_lines and LIST_ITEM.fullmatch(line):
                raise Refusal(f"{path}: the head removes a list item that main keeps: {line[:80]}")
        for line in ours_lines:
            if HEADING.fullmatch(line) and line not in old_lines and line not in theirs_lines:
                headings.append(line)
            elif LIST_ITEM.fullmatch(line) and line not in old_lines and line not in theirs_lines:
                added.append({"line": line})
    return {"path": path, "start": merge_file(repo, base, head, main, "--theirs"), "head": head.decode("utf-8"),
            "added": added, "headings": headings, "main_items": [line for line in main.decode("utf-8").split("\n")
                                                                  if LIST_ITEM.fullmatch(line)]}


def part_section_lists(sync, text: str, part: str, href: str) -> bool:
    """Whether the copy of *part* (its "part-N/README.md") on a folder page, the section under the heading that links
    it, holds an item linking *href*, as with_part_lists writes them."""
    current = None
    for row in text.split("\n"):
        heading = sync.PART_HEADING.match(row)
        if heading:
            current = heading.group(2)
        elif sync.HEADING.match(row):
            current = None
        elif current == part and (item := sync.simple_item(row, code=True)) and item.group(2) == href:
            return True
    return False


def heading_above(sync, lines: list[str], index: int) -> int:
    """The line of the heading (of level 2 or more, as the sync reads sections) above line *index*, or -1."""
    return next((number for number in range(index - 1, -1, -1) if sync.HEADING.match(lines[number])), -1)


def section_neighbours(sync, lines: list[str], index: int) -> tuple[list[str], list[str], list[str]]:
    """The neighbours of the list item at line *index* of the head's page, as the sync places a page among its module's:
    the folder's own pages its section lists before it and after it, and the section's title (none above the first
    heading). Between two sections, an item joins the one it is in, as on the head's page."""
    top = heading_above(sync, lines, index)
    bottom = next((number for number in range(index + 1, len(lines)) if sync.HEADING.match(lines[number])),
                  len(lines))
    before = [page for line in lines[top + 1:index] if (page := sync.own_page(line))]
    after = [page for line in lines[index + 1:bottom] if (page := sync.own_page(line))]
    return before, after, [lines[top].strip().lstrip("#").strip()] if top >= 0 else []


def folder_pages_child(root: Path, jobs_file: Path) -> int:
    """In a child process (see pinned_child), on the worktree *root*: list each job's items with main's pinned sync's
    add_to_listing, each beside its own section's items as on the head's page, then refresh the copies of the parts
    the head added items to with its with_part_lists. Then check that each item sits under the heading it has on the
    head's page (or in its part's copy), and that each heading the head added is there; print what happened as
    JSON."""
    import sync_wiki as sync  # noqa: PLC0415  (main's pinned sync, served by PinnedFinder, with the installed Autoform)

    results = []
    jobs = json.loads(jobs_file.read_text(encoding="utf-8"))
    for job in sorted(jobs, key=lambda job: (-job["path"].count("/"), job["path"])):  # parts before their parents
        readme = root / job["path"]
        head = job["head"].split("\n")
        outcome = []
        part_items: list[tuple[int, str, str]] = []  # (its place in outcome, its part's page, its link)
        own_items: list[tuple[int, str, int]] = []  # (its place in outcome, its page, its line on the head's page)
        for item in job["added"]:
            line = item["line"]
            # An item of a part's copy links "part-N/<page>", which own_page, reading only the folder's own pages,
            # does not return: it is read by its link, and the part's copy regenerated from the part's own page.
            simple = sync.simple_item(line, code=True)
            href = simple.group(2) if simple else None
            if href is not None and sync.destination(href) == "part":
                part_items.append((len(outcome), f"{href.split('/', 1)[0]}/README.md", href))
                outcome.append({"line": line, "result": "regenerated as a part list"})
                continue
            link = sync.own_page(line)
            index = head.index(line)
            if link is not None:
                own_items.append((len(outcome), link, index))
            if link is not None and link in sync.listed_links(readme):
                outcome.append({"line": line, "result": "already listed"})
                continue
            before, after, section = section_neighbours(sync, head, index)
            result = sync.add_to_listing(readme, line, before, after, section)
            outcome.append({"line": line, "result": result or "listed"})
        # Only the parts the head added items to have copies to refresh, as the scoped sync refreshes only the parts
        # that list a page it adds: every other copy stays as Git merged it.
        parts = sorted({part for _, part, _ in part_items})
        unrefreshed, dropped, refreshed = [], [], False
        if parts:
            text, newline = sync.read_page(readme)
            copied, unrefreshed, dropped = sync.with_part_lists(readme, text, set(parts))
            refreshed = copied != text
            if refreshed:
                sync.write_page(readme, copied, newline)
        text, _ = sync.read_page(readme)
        for place, part, href in part_items:
            if not part_section_lists(sync, text, part, href):
                outcome[place]["result"] = f"not in the copy of {part} after its refresh"
        final = text.split("\n")
        for place, link, index in own_items:
            if outcome[place]["result"] not in ("listed", "already listed"):
                continue
            where = [number for number, line in enumerate(final) if sync.own_page(line) == link]
            above = heading_above(sync, head, index)
            wanted = head[above].strip() if above >= 0 else ""
            got = [final[top].strip() if (top := heading_above(sync, final, number)) >= 0 else "" for number in where]
            if got != [wanted]:
                outcome[place]["result"] = (f"listed under {' and '.join(map(repr, got)) or 'nothing'}, not under "
                                            f"{wanted!r} as on the head's page")
        lines = {line.strip() for line in final}
        dropped_headings = [heading for heading in job["headings"] if heading.strip() not in lines]
        results.append({"path": job["path"], "items": outcome, "parts": parts, "parts_refreshed": refreshed,
                        "parts_unrefreshed": unrefreshed, "part_lines_replaced": dropped,
                        "headings_dropped": dropped_headings, "listed": sync.listed_links(readme)})
    print(json.dumps(results))
    return 0


# ---------------------------------------------------------------------------------------------------------------
# The sandbox: main's pinned scripts, run on the worktree as data, in a scrubbed environment

def imported_names(source: str) -> set[str]:
    """The names a module's source imports that could be modules of scripts/: each top-level name of an absolute import,
    each name under the `scripts` package, and each name of a relative import."""
    names: set[str] = set()
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Import):
            for alias in node.names:
                parts = alias.name.split(".")
                names.add(parts[1] if parts[0] == "scripts" and len(parts) > 1 else parts[0])
        elif isinstance(node, ast.ImportFrom):
            parts = (node.module or "").split(".")
            if node.level or parts == ["scripts"]:
                names |= {alias.name for alias in node.names}
            if node.module:
                names.add(parts[1] if parts[0] == "scripts" and len(parts) > 1 else parts[0])
    return names


def off_the_import_path() -> None:
    """Take this script's folder off the import path, where the checker and bump_branch.py put it when loaded."""
    folders = {OWN_FOLDER, os.path.realpath(HERE)}
    sys.path[:] = [entry for entry in sys.path if not (isinstance(entry, str)
                                                        and os.path.realpath(entry or os.curdir) in folders)]


def blob_id(data: bytes, algorithm: str) -> str:
    """The Git object id of a blob holding *data*."""
    return hashlib.new(algorithm, b"blob %d\0" % len(data) + data).hexdigest()


def own_code_check(repo: Repo, main: str) -> dict:
    """This script's folder, its checkout's scripts/, as it is on disk, against main's scripts/ at *main*: the same
    files with the same blobs, and no other file. Only the untracked files of a __pycache__ folder, which neither main
    nor that checkout tracks, are left out, as this process reads no cached bytecode (see the top of this file). Run
    before anything of that folder is imported: a guard against a stale or wrong checkout, as only a checkout of main's
    code never runs the head's."""
    algorithm = {"sha1": "sha1", "sha256": "sha256"}[repo.text("rev-parse", "--show-object-format")]
    folder = HERE.name
    tree = repo.text("rev-parse", "--verify", "--end-of-options", f"{main}:{folder}")
    at_main = {}
    for entry in repo.run("ls-tree", "-r", "-z", "--full-tree", main, "--", folder)[1].split(b"\0"):
        if entry:
            meta, path = entry.split(b"\t", 1)
            at_main[path.decode("utf-8", "surrogateescape")] = meta.split()[2].decode()
    on_disk = {}
    for top, folders, files in os.walk(HERE):
        links = [name for name in folders if os.path.islink(os.path.join(top, name))]
        folders[:] = sorted(name for name in folders if name not in links)
        for name in sorted(files) + links:
            place = os.path.join(top, name)
            path = f"{folder}/{Path(place).relative_to(HERE).as_posix()}"
            data = os.fsencode(os.readlink(place)) if os.path.islink(place) else Path(place).read_bytes()
            on_disk[path] = blob_id(data, algorithm)
    code, out = Repo(HERE.parent).run("ls-files", "-z", "--", folder, ok=tuple(range(256)))
    tracked = set(os.fsdecode(out).split("\0")) if code == 0 else set(on_disk)  # not a checkout: nothing is untracked
    ignored = sorted(path for path in on_disk if path not in at_main and path not in tracked
                     and "__pycache__" in path.split("/")[:-1])
    return {"commit": main, "folder": folder, "tree": tree, "files": len(at_main),
            "differing": sorted(path for path, oid in at_main.items() if on_disk.get(path) != oid),
            "extra": sorted(set(on_disk) - set(at_main) - set(ignored)), "ignored_bytecode": ignored}


def load_scripts() -> None:
    """Import the checker and graph_files from this script's folder, once own_code_check has passed, and set the paths
    the checker gives."""
    global fms, gf, LEDGER, LEDGER_FILE, LEDGER_DIR
    sys.path.insert(0, str(HERE))
    try:
        fms = importlib.import_module("check_formal_math_sync")
        gf = importlib.import_module("graph_files")
    finally:
        off_the_import_path()
    LEDGER = Path(fms.MANIFEST)  # read and written repository-relative, as load_revision reads it
    LEDGER_FILE = LEDGER.as_posix()
    LEDGER_DIR = fms.shard_directory(LEDGER).as_posix() + "/"


def pinned_code(repo: Repo, main: str) -> dict[str, tuple[str, str]]:
    """The files this script runs on the merge, as main has them, by path: its mode and blob. They are the entry points
    (PINNED_ENTRIES) of main's scripts/, every module of main's scripts/ they import, transitively, and the site
    configuration, which the sync and Autoform read as code (they import the Markdown extensions it names)."""
    listing = repo.entries(main, "scripts", SITE_CONFIG)
    modules = {path[len("scripts/"):-len(".py")]: entry for path, entry in listing.items()
               if re.fullmatch(r"scripts/\w+\.py", path)}
    found: dict[str, tuple[str, str]] = {}
    pending = [name for name in PINNED_ENTRIES if name in modules]
    while pending:
        name = pending.pop()
        if name not in found:
            found[name] = modules[name]
            source = repo.blobs([modules[name][1]])[0].decode("utf-8")
            pending += sorted((imported_names(source) & set(modules)) - set(found))
    pinned = {f"scripts/{name}.py": entry for name, entry in sorted(found.items())}
    if SITE_CONFIG in listing:
        pinned[SITE_CONFIG] = listing[SITE_CONFIG]
    return pinned


def git_settings(repo: Repo, tree: str) -> dict[str, tuple[str, str]]:
    """The entries of *tree* that tell Git how to check it out: every .gitattributes, at any depth (filters, merge
    drivers, Git LFS), .lfsconfig and .gitmodules, and every submodule (gitlink), by path: its mode and object."""
    _, out = repo.run("ls-tree", "-r", "-z", "--full-tree", tree)
    found = {}
    for record in out.split(b"\0"):
        if record:
            meta, raw = record.split(b"\t", 1)
            mode, kind, oid = meta.decode("ascii").split()
            path = os.fsdecode(raw)
            if kind == "commit" or path in GIT_SETTINGS_ROOT or path.rsplit("/", 1)[-1] == ".gitattributes":
                found[path] = (mode, oid)
    return found


def repository_filters(where: Path) -> list[str]:
    """The names of the filters that the repository's own configuration defines as a guarded Git reads it in *where*
    (the repository's root, or a worktree, where an includeIf on its gitdir may define more), and Git LFS's, whatever
    defines it. A guarded Git reads neither the system's nor the user's configuration, nor any GIT_ variable."""
    _, out = guarded(where, []).run("config", "--get-regexp", r"^filter\.", ok=(0, 1))
    names = {line.split(None, 1)[0][len("filter."):].rsplit(".", 1)[0]
             for line in out.decode("utf-8", "replace").splitlines() if line.startswith("filter.")}
    return sorted(names | {"lfs"})


def git_overrides(filters: list[str], child: bool = False) -> dict[str, str]:
    """The settings of a Git that touches the worktree (WORKTREE_GIT): every filter in *filters* emptied and made
    optional, so that none runs, and for a child (CHILD_GIT) no credential helper, askpass or SSH."""
    overrides = dict(WORKTREE_GIT)
    for name in filters:
        overrides.update({f"filter.{name}.{key}": "" for key in FILTER_KEYS})
        overrides[f"filter.{name}.required"] = "false"
    if child:
        overrides.update(CHILD_GIT)
    return overrides


def scrubbed_git_env() -> dict[str, str]:
    """The operator's environment without any GIT_ variable (which could point Git elsewhere or configure it), for a
    Git that reads neither the system's nor the user's configuration, smudges no LFS file, fetches nothing it lacks
    and cannot prompt."""
    env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_LFS_SKIP_SMUDGE="1", GIT_NO_LAZY_FETCH="1",
               GIT_TERMINAL_PROMPT="0")
    return env


def guarded(root: Path, filters: list[str]) -> Repo:
    """The Git of every command of this script that touches the worktree (adding, reading, staging, resetting or
    removing it): scrubbed_git_env's environment and git_overrides' settings, so that no hook, filter, LFS or
    submodule of the system, the user or the repository runs, and nothing is fetched."""
    options = [item for key, value in git_overrides(filters).items() for item in ("-c", f"{key}={value}")]
    return Repo(root, (options, scrubbed_git_env()))


def safe_path(value: str, worktree: Path) -> str:
    """A PATH with only absolute folders outside the worktree: an empty or relative entry would find commands in the
    current folder, which is the worktree, as would an entry inside it."""
    inside = [worktree.absolute(), worktree.resolve()]
    kept = []
    for entry in value.split(os.pathsep):
        if not entry or not os.path.isabs(entry):
            continue
        if any(Path(os.path.abspath(entry)).is_relative_to(place) or Path(entry).resolve().is_relative_to(place)
               for place in inside):
            continue
        kept.append(entry)
    return os.pathsep.join(dict.fromkeys(kept))


def child_env(home: Path, worktree: Path, filters: list[str] = ()) -> dict[str, str]:
    """The environment of every command this script runs on the worktree: only what the tools need of this one
    (ENV_KEPT and the locale), a PATH of absolute folders outside the worktree, an empty home, no Python bytecode, and a
    Git that reads neither the system's nor the user's configuration, runs no hook, filter, LFS or submodule, has no
    credential helper, askpass or SSH, cannot prompt, fetches nothing and may use no transport but local files: no
    token, credential, agent socket or proxy setting reaches the child, and its Git reaches no network."""
    env = {key: value for key, value in os.environ.items() if key in ENV_KEPT or key.startswith("LC_")}
    env["PATH"] = safe_path(env.get("PATH", os.defpath), worktree)
    overrides = git_overrides(list(filters), child=True)
    env.update(HOME=str(home), PYTHONDONTWRITEBYTECODE="1", GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_TERMINAL_PROMPT="0", GIT_ALLOW_PROTOCOL="file", GIT_LFS_SKIP_SMUDGE="1", GIT_NO_LAZY_FETCH="1",
               GIT_CONFIG_COUNT=str(len(overrides)))
    for number, (key, value) in enumerate(overrides.items()):
        env[f"GIT_CONFIG_KEY_{number}"], env[f"GIT_CONFIG_VALUE_{number}"] = key, value
    return env


@dataclass
class Sandbox:
    """Where this script's children run: main's pinned scripts, copied out of Git into a folder of their own outside the
    worktree (*pinned*), the worktree they work on as data, and an empty home. Each child is this script, run with
    `python -I` (no environment variable, user site or script folder on its path), which serves the pinned scripts
    (see pinned_child), in child_env's environment."""
    pinned: Path
    worktree: Path
    home: Path
    main: str
    filters: list[str] = field(default_factory=list)

    def env(self) -> dict[str, str]:
        return child_env(self.home, self.worktree, self.filters)

    @property
    def git(self) -> Repo:
        return guarded(self.worktree, self.filters)

    def has(self, name: str) -> bool:
        return (self.pinned / "scripts" / f"{name}.py").is_file()

    def missing(self, name: str) -> str:
        return "" if self.has(name) else f"main has no scripts/{name}.py"

    def command(self, mode: str, *args: str) -> list[str]:
        return [sys.executable, "-I", str(HERE / "remerge_bookkeeping.py"), "_pinned", str(self.pinned),
                str(self.worktree), mode, *args]

    def run(self, mode: str, *args: str) -> tuple[int, str]:
        return run(self.command(mode, *args), self.worktree, self.env())


def pin(repo: Repo, pinned: dict[str, tuple[str, str]], into: Path) -> None:
    """Write main's pinned modules of scripts/ under *into*, from Git's objects."""
    for path, (_, oid) in pinned.items():
        if path.endswith(".py"):
            target = into / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(repo.blobs([oid])[0])


class PinnedFinder(importlib.abc.MetaPathFinder, importlib.abc.Loader):
    """In a child, serves main's pinned scripts and keeps the merge's own code out. A module of main's scripts/ that
    this run uses (`name` or `scripts.name`) is compiled from its pinned copy, outside the worktree, under the file name
    it has in the worktree, so that the paths it derives from its own file (its ROOT) are the worktree's and it reads
    and writes the merge as data. Any other import that would load a file of the worktree, as a module the merge adds
    to scripts/ would shadow an installed one once a script puts its own folder on sys.path, is refused."""

    def __init__(self, code: Path, worktree: Path) -> None:
        self.folder, self.worktree = code, worktree.resolve()
        self.places = (Path(os.path.abspath(worktree)), self.worktree)

    def inside(self, place: str) -> bool:
        """Whether *place* (an empty one is the current folder) is in the worktree, as written or once resolved."""
        written = Path(os.path.abspath(place or os.curdir))
        return any(written.is_relative_to(root) or written.resolve().is_relative_to(root) for root in self.places)

    def scrub(self) -> None:
        """Take the worktree's folders off sys.path, as a pinned script puts its own folder there (its __file__ is in
        the worktree): no import may search the merge."""
        sys.path[:] = [entry for entry in sys.path if not (isinstance(entry, str) and self.inside(entry))]

    def place(self, name: str) -> Path:
        return self.worktree / "scripts" / f"{name}.py"

    def code(self, name: str) -> types.CodeType:
        return compile((self.folder / f"{name}.py").read_bytes(), str(self.place(name)), "exec", dont_inherit=True)

    def find_spec(self, fullname: str, path=None, target=None):
        self.scrub()
        if fullname == "scripts":
            return importlib.util.spec_from_loader(fullname, self, is_package=True)
        name = fullname.removeprefix("scripts.")
        if "." not in name and (self.folder / f"{name}.py").is_file():
            return importlib.util.spec_from_loader(fullname, self, origin=str(self.place(name)))
        spec = importlib.machinery.PathFinder.find_spec(fullname, path)
        for place in [] if spec is None else [spec.origin, *(spec.submodule_search_locations or [])]:
            if place and place not in ("built-in", "frozen") and self.inside(place):
                raise ImportError(f"refusing to import {fullname} from the merge ({place}): only main's pinned "
                                  "scripts run")
        return None

    def create_module(self, spec):
        return None

    def exec_module(self, module: types.ModuleType) -> None:
        if module.__name__ == "scripts":
            module.__path__ = []  # its modules come from this finder alone
            return
        name = module.__name__.removeprefix("scripts.")
        module.__file__ = str(self.place(name))
        try:
            exec(self.code(name), module.__dict__)
        finally:
            self.scrub()


def pinned_child(pinned: Path, worktree: Path, mode: str, args: list[str]) -> int:
    """A child: run main's pinned scripts on the worktree. This script's own modules (the checkout it is run from) are
    dropped first, so that every module of scripts/ comes from *pinned* (see PinnedFinder). Modes: `run NAME ARGS...`
    runs a pinned script as __main__; `unittest NAME` runs a pinned test module; `folder-pages JOBS` regenerates folder
    pages with the pinned sync (folder_pages_child)."""
    for name in [name for name, module in sys.modules.items() if name != "__main__"
                 and (origin := getattr(module, "__file__", None)) and Path(origin).resolve().parent == HERE]:
        del sys.modules[name]
    off_the_import_path()
    finder = PinnedFinder(pinned / "scripts", worktree)
    sys.meta_path.insert(0, finder)
    if mode == "run":
        module = types.ModuleType("__main__")
        module.__file__ = str(finder.place(args[0]))
        sys.modules["__main__"] = module
        sys.argv = [module.__file__, *args[1:]]
        exec(finder.code(args[0]), module.__dict__)
        return 0
    if mode == "unittest":
        import unittest  # noqa: PLC0415

        program = unittest.main(module=importlib.import_module(args[0]), argv=["remerge-pinned"], exit=False)
        return 0 if program.result.wasSuccessful() else 1
    if mode == "folder-pages":
        return folder_pages_child(worktree, Path(args[0]))
    raise SystemExit(f"unknown mode {mode!r}")


def prefetch(repo: Repo, *revisions: str) -> int:
    """Make every object of these commits' trees local before a child runs, fetched by this process from a partial
    clone's promisor remote if need be: a child's Git reaches no network (see child_env). Returns how many were
    missing."""
    missing: list[str] = []
    for revision in revisions:
        _, out = repo.run("rev-list", "--objects", "--no-walk", "--missing=print", revision)
        missing += [line[1:].split()[0] for line in out.decode().splitlines() if line.startswith("?")]
    if missing:
        repo.run("cat-file", "--batch", data="".join(f"{oid}\n" for oid in dict.fromkeys(missing)).encode(),
                 ok=(0, 128))
    return len(missing)


def run(command: list[str], cwd: Path, env: dict[str, str], timeout: int = 3600) -> tuple[int, str]:
    """A command's exit status and its combined output, in the environment given (a child's: see child_env)."""
    try:
        done = subprocess.run(command, cwd=cwd, capture_output=True, text=True, timeout=timeout, env=env, check=False)
    except subprocess.TimeoutExpired:
        return 124, f"timed out after {timeout} s"
    except OSError as error:
        return 127, str(error)
    return done.returncode, (done.stdout + done.stderr)


def tail(text: str) -> str:
    return "\n".join(text.rstrip().split("\n")[-OUTPUT_TAIL:])


def autoform_available() -> bool:
    """Whether this interpreter, which the children run in, has Autoform."""
    return importlib.util.find_spec("autoform_cli") is not None


def autoform_command(path: str | None = None) -> str | None:
    """The autoform executable beside this interpreter, else on *path* (a child's PATH: see safe_path)."""
    beside = Path(sys.executable).parent / "autoform"
    return str(beside) if beside.is_file() else shutil.which("autoform", path=path)


def checkpoint(repo: Repo, sandbox: Sandbox, label: str) -> None:
    """Commit what the worktree holds so far, staged, as a scratch commit on top of its HEAD (never kept): each later
    step is then judged, and reads the tree, against the state the earlier steps left, not against the merge."""
    tree = sandbox.git.text("write-tree")
    parent = sandbox.git.text("rev-parse", "--verify", "HEAD")
    commit = repo.text("commit-tree", tree, "-p", parent, data=f"remerge-bookkeeping: {label}\n".encode(),
                       env=SCRATCH_IDENTITY)
    sandbox.git.run("reset", "--quiet", "--soft", commit)


def worktree_changes(git: Repo) -> list[str]:
    """The paths that differ from the worktree's HEAD, untracked ones included, read by its guarded Git."""
    _, out = git.run("status", "--porcelain=v1", "-z", "--untracked-files=all", "--no-renames")
    return sorted({os.fsdecode(record[3:]) for record in out.split(b"\0") if record})


def stage(git: Repo, paths: list[str]) -> None:
    if paths:
        git.run("add", "-A", "--", *paths)


def checks(sandbox: Sandbox, skip: bool) -> list[dict]:
    """The checks of the resolved merge, each passed, failed or skipped, with why. Each runs main's pinned scripts, or
    the installed Autoform, on the worktree in a child's environment. None runs the merge's code, so `scripts/check.sh`,
    which runs the checkout's own scripts and tests, is not run: CI runs it on the pushed head."""
    worktree, main, found = sandbox.worktree, sandbox.main, []

    def check(name: str, shown: str, command: list[str], missing: str = "") -> None:
        if skip or missing:
            found.append({"name": name, "command": shown, "status": "skipped", "reason": missing or "--skip-checks"})
            return
        code, output = run(command, worktree, sandbox.env())
        found.append({"name": name, "command": shown, "status": "passed" if code == 0 else "failed", "exit": code,
                      "output": tail(output)})

    pinned = f"main's pinned scripts at {main[:12]}:"
    check("formal-math sync manifest", f"{pinned} scripts/check_formal_math_sync.py --base {main}",
          sandbox.command("run", "check_formal_math_sync", "--root", str(worktree), "--base", main),
          sandbox.missing("check_formal_math_sync"))
    autoform = autoform_command(sandbox.env()["PATH"])
    no_autoform = "" if autoform else "Autoform is not installed here (docs/BLUEPRINT.md installs it)"
    # CI checks the graph on a checkout without the archived v1/ and the standalone Atlas/, whose declarations would
    # otherwise read as second definitions; they are moved aside for this check alone.
    aside = worktree.parent / "aside"
    aside.mkdir(exist_ok=True)
    moved = [name for name in GRAPH_CHECK_EXCLUDES if (worktree / name).is_dir()]
    for name in moved:
        os.rename(worktree / name, aside / name)
    try:
        check("graph: declarations and dependencies", "autoform check blueprint --lean-root .",
              [autoform or "autoform", "check", "blueprint", "--lean-root", "."],
              no_autoform or ("" if (worktree / "blueprint").is_dir() else "blueprint is not in this tree"))
    finally:
        for name in moved:
            os.rename(aside / name, worktree / name)
    check("graph: move ledger", f"{pinned} scripts/card_moves.py check --base {main}",
          sandbox.command("run", "card_moves", "check", "--base", main), sandbox.missing("card_moves"))
    check("graph: taxonomy and docstring baseline", f"{pinned} python3 -m unittest scripts.test_blueprint_taxonomy",
          sandbox.command("unittest", "test_blueprint_taxonomy"),
          sandbox.missing("test_blueprint_taxonomy") or ("" if autoform_available() else no_autoform))
    found.append({"name": "preflight", "command": "scripts/check.sh preflight", "status": "skipped",
                  "reason": "it runs the checkout's own scripts and tests, and this script runs none of the merge's "
                            "code; CI runs it on the pushed head"})
    found.append({"name": "build", "command": "scripts/check.sh build", "status": "skipped",
                  "reason": "needs a full Lean build (compiler diagnostics, declaration collisions, compiled policy)"})
    return found


# ---------------------------------------------------------------------------------------------------------------
# The whole run

def short_name(revision: str) -> str:
    """A revision as a merge message names it: a branch without its remote, or a commit's first 12 digits."""
    if re.fullmatch(r"[0-9a-f]{12,64}", revision):
        return revision[:12]
    for prefix in ("refs/heads/", "refs/remotes/origin/", "refs/remotes/", "refs/", "origin/"):
        if revision.startswith(prefix):
            return revision[len(prefix):]
    return revision


def build_tree(repo: Repo, tree: str, writes: dict[str, bytes | None], modes: dict[str, str]) -> str:
    """*tree* with *writes* applied (None deletes a file), written through a temporary index, by a Git that runs no
    hook or file-system monitor (PLUMBING_GIT)."""
    with tempfile.TemporaryDirectory() as temp:
        env = {"GIT_INDEX_FILE": str(Path(temp) / "index")}
        repo.run("read-tree", tree, env=env)
        lines = []
        for path, data in sorted(writes.items()):
            if data is None:
                lines.append(f"0 {'0' * 40}\t{path}")
            else:
                lines.append(f"{modes.get(path, '100644')} {repo.hash_blob(data)}\t{path}")
        if lines:
            repo.run("update-index", "-z", "--index-info", data="\0".join(lines).encode("utf-8") + b"\0", env=env)
        return repo.text("write-tree", env=env)


def resolve(repo: Repo, head_ref: str, main_ref: str, *, commit: bool, branch: str | None, skip_checks: bool,
            workdir: str | None, own_code: dict | None = None) -> tuple[int, dict]:
    """Merge main into the head, resolve the bookkeeping conflicts and check the result: (exit status, report)."""
    head, main = repo.commit(head_ref), repo.commit(main_ref)
    report: dict = {"schema": "remerge-bookkeeping-proof/v1", "head": head, "head_ref": head_ref, "main": main,
                    "main_ref": main_ref}
    if own_code is not None:
        report["own_code"] = own_code
    bases = repo.text("merge-base", "--all", head, main).split()
    report["merge_base"], report["merge_bases"] = bases[0], bases
    merge = merge_tree(repo, head, main)
    report["merge_tree"] = merge.tree
    if not merge.conflicts:
        report.update(status="no-conflict", reason="the head merges into main cleanly; nothing to do")
        return EXIT_CLEAN, report
    conflicts = [{"path": path, "kind": kind_of(path) or "not bookkeeping",
                  "stages": {str(n): oid for n, (_, oid) in sorted(stages.items())}}
                 for path, stages in sorted(merge.conflicts.items())]
    report["conflicts"] = conflicts
    odd = sorted({f"{kind} {path}" for paths, kind, _ in merge.messages if kind not in MERGEABLE for path in paths})
    refused = [entry["path"] for entry in conflicts if entry["kind"] == "not bookkeeping"]
    if refused or odd:
        report.update(status="refused", reason="a conflict outside the bookkeeping files" if refused
                      else "a conflict of a kind this script does not resolve", refused_paths=refused or odd)
        return EXIT_REFUSED, report
    # Only main's copy of the code this script runs on the merge is ever run (see Sandbox): a head that would make the
    # merge's copy differ from it is refused, so that the two cannot disagree.
    pinned = pinned_code(repo, main)
    merged = repo.entries(merge.tree, *pinned) if pinned else {}
    report["pinned"] = {"commit": main, "files": {path: oid for path, (_, oid) in pinned.items()}}
    changed = [path for path in pinned if merged.get(path) != pinned[path]]
    # Nor does it let the merge tell Git how to check files out: its attributes (filters, Git LFS), LFS settings and
    # submodules must be main's.
    settings, merged_settings = git_settings(repo, main), git_settings(repo, merge.tree)
    changed += [path for path in settings.keys() | merged_settings.keys()
                if settings.get(path) != merged_settings.get(path)]
    if changed:
        report.update(status="refused", refused_paths=sorted(changed),
                      reason="the head changes files that this script runs on the merge, or that tell Git how to check "
                             "it out, which it takes only as main has them: "
                             f"{', '.join(sorted(changed))}; merge it by hand")
        return EXIT_REFUSED, report
    by_kind: dict[str, list[str]] = {}
    for entry in conflicts:
        by_kind.setdefault(entry["kind"], []).append(entry["path"])
    resolved_files = {entry["path"] for entry in conflicts}
    differing: set[str] = set()
    try:
        writes: dict[str, bytes | None] = {}
        resolutions: dict = {}
        rerecord: dict[str, tuple[str, str]] = {}
        if "provenance" in by_kind:
            plan = plan_ledger(repo, bases, head, main, merge, by_kind["provenance"])
            resolved_files.update(plan.writes)
            writes.update({path: None if text is None else text.encode("utf-8") for path, text in plan.writes.items()})
            rerecord = plan.rerecord
            resolutions["provenance"] = plan.report
            differing = plan.differing

        def side(path: str, number: int) -> str | None:
            stages = merge.conflicts[path]
            return repo.blobs([stages[number][1]])[0].decode("utf-8") if number in stages else None

        for path in by_kind.get("links", []):
            text, stats = merge_links(path, side(path, 1), side(path, 2), side(path, 3))
            writes[path] = text.encode("utf-8")
            resolutions.setdefault("links", []).append({"path": path, **stats})
        if TAXONOMY in by_kind.get("taxonomy", []):
            text, stats = merge_taxonomy(side(TAXONOMY, 1), side(TAXONOMY, 2), side(TAXONOMY, 3))
            writes[TAXONOMY] = text.encode("utf-8")
            resolutions["taxonomy"] = stats
        jobs = [plan_folder_page(repo, path, merge.conflicts[path]) for path in by_kind.get("folder-page", [])]
        for job in jobs:
            writes[job["path"]] = job["start"].encode("utf-8")
        if WIKI_SYNC in by_kind.get("wiki-sync", []):
            if 3 not in merge.conflicts[WIKI_SYNC]:
                raise Refusal(f"{WIKI_SYNC}: main deleted it; merge it by hand")
            writes[WIKI_SYNC] = repo.blobs([merge.conflicts[WIKI_SYNC][3][1]])[0]
            old, ours = ((json.loads(text)["docstrings"] if text else {}) for text in (side(WIKI_SYNC, 1),
                                                                                      side(WIKI_SYNC, 2)))
            resolutions["wiki_sync_head_changes"] = {key: ours.get(key) for key in set(old) | set(ours)
                                                     if old.get(key) != ours.get(key)}
        if (jobs or WIKI_SYNC in writes) and not autoform_available():
            raise Refusal("regenerating scripts/wiki-sync.json or a folder page needs Autoform, installed as "
                          "docs/BLUEPRINT.md says; it is not importable here")
        if (jobs or WIKI_SYNC in writes) and "scripts/sync_wiki.py" not in pinned:
            raise Refusal("regenerating scripts/wiki-sync.json or a folder page needs main's scripts/sync_wiki.py")
        if (rerecord or "provenance" in by_kind) and "scripts/check_formal_math_sync.py" not in pinned:
            raise Refusal("merging the ledger needs main's scripts/check_formal_math_sync.py")
    except Refusal as refusal:
        report.update(status="refused", reason=str(refusal), refused_paths=[entry["path"] for entry in conflicts])
        return EXIT_REFUSED, report
    present = repo.entries(merge.tree, *writes) if writes else {}
    modes = {path: mode for path, (mode, _) in present.items()}
    first = build_tree(repo, merge.tree, writes, modes)
    message = (f"Merge {short_name(main_ref)} into {short_name(head_ref)}: resolve bookkeeping conflicts\n\n"
               "Resolved by scripts/remerge_bookkeeping.py:\n"
               + "".join(f"- {entry['path']} ({entry['kind']})\n" for entry in conflicts))
    report["commit_message"] = message
    scratch = repo.text("commit-tree", first, "-p", head, "-p", main, data=message.encode("utf-8"),
                        env=SCRATCH_IDENTITY)
    temp = Path(tempfile.mkdtemp(prefix="remerge-", dir=workdir))
    worktree = temp / temp.name  # a name of its own: Git names the worktree's records after it, and runs may overlap
    sandbox = Sandbox(temp / "pinned", worktree, temp / "home", main, repository_filters(repo.root))
    sandbox.home.mkdir()
    pin(repo, pinned, sandbox.pinned)
    try:
        return in_worktree(repo, sandbox, scratch, report, resolutions, rerecord, differing, jobs, by_kind, head,
                           merge, message, resolved_files, commit=commit,
                           branch=branch or f"remerge/{short_name(head_ref)}", skip_checks=skip_checks)
    except Refusal as refusal:
        report.update(status="refused", reason=str(refusal))
        return EXIT_REFUSED, report
    except GitError as error:
        report.update(status="error", reason=str(error))
        return EXIT_ERROR, report
    finally:
        git = guarded(repo.root, sandbox.filters)
        removed = git.run("worktree", "remove", "--force", str(worktree), ok=tuple(range(256)))[0] == 0
        shutil.rmtree(temp, ignore_errors=True)
        if not removed:  # never made, or half made: forget its records, if any
            git.run("worktree", "prune", ok=tuple(range(256)))


def in_worktree(repo: Repo, sandbox: Sandbox, scratch: str, report: dict, resolutions: dict,
                rerecord: dict[str, tuple[str, str]], differing: set[str], jobs: list[dict],
                by_kind: dict[str, list[str]], head: str, merge: Merge, message: str,
                resolved_files: set[str], *, commit: bool, branch: str, skip_checks: bool) -> tuple[int, dict]:
    """Finish the resolution in a worktree of the scratch merge, prove it, check it, and commit it if asked."""
    worktree, main = sandbox.worktree, sandbox.main
    # Every object the worktree and the children read is local first, as their Git fetches nothing.
    report["prefetched_objects"] = prefetch(repo, main, scratch)
    # The worktree is made empty, and its files checked out only once the filters that its own configuration defines
    # (an includeIf on its gitdir may define more than the root's) are known, so that none of them runs either.
    guarded(repo.root, sandbox.filters).run("worktree", "add", "--detach", "--no-checkout", "--quiet", str(worktree),
                                            scratch)
    sandbox.filters = sorted(set(sandbox.filters) | set(repository_filters(worktree)))
    sandbox.git.run("reset", "--hard", "--quiet", scratch)
    report["child_environment"] = {"variables": sorted(sandbox.env()),
                                   "git_config": git_overrides(sandbox.filters, child=True)}
    retired: set[str] = set()
    status, _ = finish(repo, sandbox, scratch, report, resolutions, rerecord, differing, retired, jobs, by_kind,
                       resolved_files)
    if status != EXIT_RESOLVED:
        return status, report
    report["resolved_files"] = sorted(resolved_files)
    tree = sandbox.git.text("write-tree")
    result = repo.text("commit-tree", tree, "-p", head, "-p", main, data=message.encode("utf-8"),
                       env=SCRATCH_IDENTITY)
    sandbox.git.run("reset", "--quiet", "--soft", result)
    report["result_tree"] = tree
    report["proof"] = proof(repo, report, merge, tree, head, main, rerecord, retired, by_kind)
    if not report["proof"]["ok"]:
        report.update(status="refused", reason="the mechanical proof failed (internal error); see proof")
        return EXIT_REFUSED, report
    report["checks"] = checks(sandbox, skip_checks)
    failed = [entry["name"] for entry in report["checks"] if entry["status"] == "failed"]
    if failed:
        report.update(status="checks-failed", reason=f"failed: {', '.join(failed)}; nothing committed")
        return EXIT_CHECKS, report
    report["status"] = "resolved"
    if commit:
        report["commit"], report["branch"] = make_commit(repo, tree, head, main, message, branch)
    return EXIT_RESOLVED, report


def stale_rows(worktree: Path, differing: set[str], done: set[str]) -> tuple[dict[str, tuple[str, str]], list[str]]:
    """The rows the merge took from one side that no longer describe the merged file, as the checker would find them:
    a diverged row whose file the merge changed, to record again from the merged bytes with its own rationale and a
    note, and a row whose file the merge removed, to retire. Refuses any other such row."""
    ledger, problems = fms.load(worktree / LEDGER)
    if ledger is None:
        raise Refusal(f"the merged ledger does not read: {'; '.join(problems)}")
    record, retire = {}, []
    for row in ledger["rows"]:
        path = row["path"]
        if path not in differing or path in done:
            continue
        target = worktree / path
        if row["disposition"] == "retired":
            if target.exists():
                raise Refusal(f"{path}: a retired row, but the merge has the file; record it by hand")
        elif not target.is_file():
            retire.append(path)
        elif sha256(target.read_bytes()) != row.get("published_sha256"):
            if row["disposition"] != "diverged":
                raise Refusal(f"{path}: the merge changed a file whose row is {row['disposition']}; record it by hand")
            record[path] = (f"{row['rationale'].strip()} Also: recorded again from the merged file after merging main.",
                            row["backport"])
    return record, retire


def finish(repo: Repo, sandbox: Sandbox, scratch: str, report: dict, resolutions: dict,
           rerecord: dict[str, tuple[str, str]],
           differing: set[str], retired: set[str], jobs: list[dict], by_kind: dict[str, list[str]],
           resolved_files: set[str]) -> tuple[int, dict]:
    """In the worktree, with main's pinned scripts: record rows again with the checker (both sides' divergences, then
    any row taken from one side that the merged file no longer matches) and retire those whose file the merge removed,
    regenerate folder pages and the docstring baseline with the sync, and refuse any write outside the files those steps
    may change. Leaves the result staged."""
    report["resolutions"] = resolutions
    worktree, main = sandbox.worktree, sandbox.main

    def record_again(paths: dict[str, tuple[str, str]]) -> str | None:
        for path, (rationale, backport) in sorted(paths.items()):
            code, output = sandbox.run("run", "check_formal_math_sync", "--root", str(worktree),
                                       "--record-divergence", path, "--rationale", rationale, "--backport", backport)
            if code:
                return f"{path}: the checker could not record it again:\n{tail(output)}"
        return None

    if why := record_again(rerecord):
        report.update(status="refused", reason=why)
        return EXIT_REFUSED, report
    if "provenance" in resolutions:
        try:
            stale, retire = stale_rows(worktree, differing, set(rerecord))
        except Refusal as refusal:
            report.update(status="refused", reason=str(refusal))
            return EXIT_REFUSED, report
        why = record_again(stale)
        for path in retire:  # the file's last committed text, which --retire reads: fetched here if need be
            last = repo.text("rev-list", "-1", scratch, "--", path)
            if last:
                repo.run("cat-file", "blob", f"{last}^:{path}", ok=(0, 128))
        if not why and retire:
            code, output = sandbox.run("run", "check_formal_math_sync", "--root", str(worktree), "--retire", *retire)
            why = f"the checker could not retire {', '.join(retire)}:\n{tail(output)}" if code else None
        if why:
            report.update(status="refused", reason=why)
            return EXIT_REFUSED, report
        rerecord.update(stale)
        retired.update(retire)
        resolutions["provenance"]["recorded_again_from_the_merged_file"] = sorted(stale)
        resolutions["provenance"]["retired_as_the_merge_removed_the_file"] = sorted(retire)
    changed = worktree_changes(sandbox.git)
    if stray := [path for path in changed if not path.startswith(LEDGER_DIR) and path != LEDGER_FILE]:
        report.update(status="refused", reason=f"recording again changed {', '.join(stray)}")
        return EXIT_REFUSED, report
    if rerecord or retired:
        resolutions["provenance"]["files_rerecorded"] = changed
        resolved_files.update(changed)
    stage(sandbox.git, changed)
    checkpoint(repo, sandbox, "the ledger")
    if jobs:
        with tempfile.NamedTemporaryFile("w", suffix=".json", encoding="utf-8", delete=False) as handle:
            json.dump(jobs, handle)
        try:
            code, output = sandbox.run("folder-pages", handle.name)
        finally:
            os.unlink(handle.name)
        try:
            pages = json.loads(output.strip().split("\n")[-1]) if code == 0 else None
        except ValueError:
            pages = None
        if pages is None:
            report.update(status="refused", reason=f"the folder-page regeneration failed:\n{tail(output)}")
            return EXIT_REFUSED, report
        for page, job in zip(sorted(pages, key=lambda page: page["path"]), sorted(jobs, key=lambda job: job["path"]),
                             strict=True):
            # Anything the sync leaves for an editor (an item it appends to a page that is not simple, or leaves
            # unlisted, a part list it cannot refresh or a copied line it replaces) is not mechanical.
            left = [f"{item['line']} ({item['result']})" for item in page["items"] if item["result"] not in LISTED]
            left += [f"part list of {part} not refreshed" for part in page["parts_unrefreshed"]]
            left += [f"part-list line replaced: {line}" for line in page["part_lines_replaced"]]
            left += [f"the head's heading dropped: {heading}" for heading in page["headings_dropped"]]
            text = (worktree / job["path"]).read_text(encoding="utf-8").split("\n")
            left += [f"main's item lost: {line}" for line in job["main_items"] if line not in text]
            if left:
                report.update(status="refused", reason=f"{page['path']}: the sync leaves this for an editor: "
                              f"{'; '.join(left)}; merge it by hand")
                return EXIT_REFUSED, report
        resolutions["folder_pages"] = pages
        allowed = set(by_kind.get("folder-page", []))
        changed = worktree_changes(sandbox.git)
        if stray := [path for path in changed if path not in allowed]:
            report.update(status="refused", reason=f"the folder-page regeneration changed {', '.join(stray)}")
            return EXIT_REFUSED, report
        stage(sandbox.git, changed)
        checkpoint(repo, sandbox, "the folder pages")
    if WIKI_SYNC in by_kind.get("wiki-sync", []):
        before = json.loads((worktree / WIKI_SYNC).read_text(encoding="utf-8"))["docstrings"]
        code, output = sandbox.run("run", "sync_wiki", "declarations", "--base", main)
        changed = worktree_changes(sandbox.git)
        stray = [path for path in changed if path != WIKI_SYNC and path not in by_kind.get("folder-page", [])]
        if code or stray:
            why = f"it would also write {', '.join(stray)}" if stray else f"it failed:\n{tail(output)}"
            report.update(status="refused", reason=f"cannot regenerate {WIKI_SYNC} with the scoped sync: {why}")
            return EXIT_REFUSED, report
        after = json.loads((worktree / WIKI_SYNC).read_text(encoding="utf-8"))["docstrings"]
        head_changed = resolutions.pop("wiki_sync_head_changes", {})
        resolutions["wiki_sync"] = {
            "head_changed": len(head_changed),
            "head_changes_not_kept": sorted(key for key, value in head_changed.items() if after.get(key) != value),
            "command": f"main's pinned scripts/sync_wiki.py declarations --base {main}",
            "entries": {"main": len(before), "result": len(after)},
            "written": sorted(key for key in after if before.get(key) != after[key]),
            "removed": sorted(set(before) - set(after)),
            "sync_output": tail(output)}
        stage(sandbox.git, changed)
    return EXIT_RESOLVED, report


def proof(repo: Repo, report: dict, merge: Merge, tree: str, head: str, main: str,
          rerecord: dict[str, tuple[str, str]], retired: set[str], by_kind: dict[str, list[str]]) -> dict:
    """The mechanical proof: the result differs from Git's own merge only in the resolved files, each of them a
    bookkeeping file, and the ledger keeps every row of both sides."""
    _, out = repo.run("diff-tree", "-r", "-z", "--no-renames", "--name-status", merge.tree, tree)
    tokens = [os.fsdecode(token) for token in out.split(b"\0") if token]
    differences = [{"status": status, "path": path} for status, path in zip(tokens[0::2], tokens[1::2], strict=True)]
    resolved = set(report["resolved_files"])
    outside = [entry["path"] for entry in differences if entry["path"] not in resolved]
    foreign = sorted(path for path in resolved if kind_of(path) is None)
    conflicted = {path for paths in by_kind.values() for path in paths}
    unresolved = sorted(conflicted - {entry["path"] for entry in differences})
    found = {"merge_tree": merge.tree, "result_tree": tree, "differences_from_merge_tree": differences,
             "identical_outside_resolved_files": not outside, "outside_resolved_files": outside,
             "resolved_files_not_bookkeeping": foreign,
             "conflicted_files_as_git_merged_them": unresolved}
    ok = not outside and not foreign
    if "provenance" in by_kind:
        expected = {entry["path"]: entry["row"]
                    for entry in report["resolutions"]["provenance"].get("merged_by_the_bump_rule", [])}
        found["ledger"] = ledger_proof(repo, head, main, tree, rerecord, retired, expected)
        ok = ok and found["ledger"]["ok"]
    markers = []
    final = repo.entries(tree, *sorted(resolved)) if resolved else {}
    for path, (_, oid) in sorted(final.items()):
        if re.search(rb"^(<{7}|>{7})( |$)", repo.blobs([oid])[0], re.M):
            markers.append(path)
    found["conflict_markers_left"] = markers
    found["ok"] = ok and not markers
    return found


def make_commit(repo: Repo, tree: str, head: str, main: str, message: str, branch: str) -> tuple[str, str]:
    """The merge commit, by the environment's author and committer, on the local *branch*: created, or moved forward
    from the head; never moved from anywhere else."""
    result = repo.text("commit-tree", tree, "-p", head, "-p", main, data=message.encode("utf-8"))
    ref = f"refs/heads/{branch}"
    repo.run("check-ref-format", ref)
    code, current = repo.run("rev-parse", "--verify", "--quiet", ref, ok=(0, 1))
    old = current.decode().strip() if code == 0 else ""
    if old and old != head:
        raise GitError(f"branch {branch} exists at {old[:12]}, not at the head {head[:12]}; pass another --branch")
    repo.run("update-ref", "-m", "remerge-bookkeeping", ref, result, old or "0" * 40)
    return result, branch


def summary(status: int, report: dict) -> str:
    lines = [f"{report.get('status', 'error')}: {report.get('reason', '')}".rstrip(": ")]
    for entry in report.get("conflicts", []):
        lines.append(f"  conflict  {entry['kind']:<16} {entry['path']}")
    for path in report.get("refused_paths", []) if status == EXIT_REFUSED else []:
        lines.append(f"  refused   {path}")
    proof_ = report.get("proof")
    if proof_:
        lines.append(f"proof: {'ok' if proof_['ok'] else 'FAILED'}; result tree {proof_['result_tree']}, identical "
                     f"to Git's merge outside the resolved files: {proof_['identical_outside_resolved_files']}")
        ledger = proof_.get("ledger")
        if ledger:
            lines.append(f"  ledger rows: head {ledger['rows']['head']}, main {ledger['rows']['main']}, result "
                         f"{ledger['rows']['result']}; dropped {len(ledger['dropped'])}, recorded again "
                         f"{len(ledger['rerecorded'])}")
    if report.get("pinned") and report.get("result_tree"):
        lines.append(f"ran from a checkout whose scripts/ is main's ({report['own_code']['files']} files at "
                     f"{report['own_code']['commit'][:12]}) and ran, on the merge, main's pinned scripts "
                     f"({len(report['pinned']['files'])} files) in a scrubbed environment")
    for entry in report.get("checks", []):
        lines.append(f"  check  {entry['status']:<15} {entry['name']}"
                     + (f" ({entry['reason']})" if entry.get("reason") else ""))
        if entry["status"] == "failed" and entry.get("output"):
            lines.extend("      " + line for line in entry["output"].split("\n")[-10:])
    if report.get("commit"):
        lines.append(f"committed {report['commit']} on branch {report['branch']} (not pushed)")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    if argv[:1] == ["_pinned"]:  # a child, which runs main's pinned scripts (see Sandbox)
        return pinned_child(Path(argv[1]), Path(argv[2]), argv[3], argv[4:])
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--head", required=True, help="the pull request's head: a ref or a commit")
    ap.add_argument("--main", default="origin/main", help="the branch to merge in (default: origin/main)")
    ap.add_argument("--commit", action="store_true", help="create the merge commit on a local branch if every check "
                    "passes (default: a dry run)")
    ap.add_argument("--branch", help="the local branch for --commit (default: remerge/<head>)")
    ap.add_argument("--proof", type=Path, help="write the mechanical proof and the report to this JSON file")
    ap.add_argument("--json", action="store_true", help="print the report as JSON")
    ap.add_argument("--skip-checks", action="store_true", help="resolve and prove, but run no check (never commits)")
    ap.add_argument("--root", type=Path, default=ROOT, help="the repository (default: this script's checkout)")
    ap.add_argument("--workdir", help="where to make the temporary worktree (default: the system's temporary folder)")
    a = ap.parse_args(argv)
    if a.commit and a.skip_checks:
        ap.error("--commit needs the checks: drop --skip-checks")
    repo = Repo(a.root.resolve())
    try:
        # This process is the checkout it runs from: compared with main's before anything of it is imported.
        own = own_code_check(repo, repo.commit(a.main))
        if own["differing"] or own["extra"]:
            paths = own["differing"] + own["extra"]
            status, report = EXIT_REFUSED, {
                "schema": "remerge-bookkeeping-proof/v1", "main": own["commit"], "main_ref": a.main, "own_code": own,
                "status": "refused", "refused_paths": paths,
                "reason": f"this script's checkout differs from main's {own['folder']}/ ({len(own['differing'])} "
                          f"files differ or are missing, {len(own['extra'])} are extra: {', '.join(paths[:5])}"
                          f"{', ...' if len(paths) > 5 else ''}): run it from a clean, up-to-date checkout of main, "
                          "never from the pull request's branch"}
        else:
            load_scripts()
            status, report = resolve(repo, a.head, a.main, commit=a.commit, branch=a.branch,
                                     skip_checks=a.skip_checks, workdir=a.workdir, own_code=own)
    except GitError as error:
        status, report = EXIT_ERROR, {"schema": "remerge-bookkeeping-proof/v1", "status": "error", "reason": str(error)}
    if a.proof:
        a.proof.write_text(json.dumps(report, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=1, ensure_ascii=False) if a.json else summary(status, report))
    return status


if __name__ == "__main__":
    sys.exit(main())
