#!/usr/bin/env python3
"""Check the math of the docstrings a branch adds or changes, as the graph-sync batch will render it.

    python3 scripts/check_docstring_math.py [--base REV] [--head REV]

A Lean pull request writes no pages: the next graph-sync batch gives each documented declaration it adds a page made
from its docstring, and stops before it commits when such a page holds a math delimiter that does not pair, until a
Lean pull request fixes the docstring on `main` (scripts/graph_batch.py, math_issues). This check finds such docstrings
before they merge. For each declaration whose docstring the Lean of --head (`HEAD` by default) adds or changes since
the commit where it leaves --base (`origin/main` by default; their merge base), it renders the page the sync writes for
it (sync_wiki.page_text, from the docstring as generate_wiki reads it) and runs the batch's own check on that page
(graph_batch.math_findings): the page as Autoform publishes it, rendered with the site's Markdown and read as the site's
check reads the built page. It prints each finding with the declaration, its file and line, and the text the site's
check shows around it: a math delimiter that does not pair, which fails the site's build, and, as a warning, a math span
that opens or closes on a space, which the site shows as typed. It exits 1 when it finds a delimiter that does not pair,
0 otherwise, and 2 when it cannot run, as when the batch history stops graph_batch.py itself.

A docstring counts as the scoped sync counts it (sync_wiki.scoped_plan): the docstring of a declaration that gets a page
from it (public, documented, in the Lean index, see generate_wiki.load_library), which --head does not deprecate, and
which the base did not have, deprecated, or documented otherwise (sync_wiki.docstring_digest: its statement and its
sources). A declaration that has a page already counts too: the batch leaves that page as it is and lists it for an
editor to compare with the new docstring. Its module must get pages, as the next batch places it: the taxonomy is
--head's with the batch's placement plan applied (graph_batch.placement_plan), for the batch that starts where the last
batch on the main the branch took in ended (window_start), however long before the branch's merge base: it places a
module new since then where the declarations it took were placed. A new module in a folder with no subject that only a
`Place:` line would place, in its pull request's description or in that of an earlier one since the last batch, which
the check cannot read, is checked as placed, as CONTRIBUTING.md asks for such a line; its page's text does not depend on
where it is placed, and the output names the module. A module there that is older than the last batch gets no pages from
a batch, and the output says that its docstrings are not checked; with no batch merged yet, or when the branch holds a
batch that did not land on that main, every module in such a folder whose docstrings it reads is checked as placed. Both
sides are read from Git with this checkout's tools, as the sync reads them, each with the Lean index of its whole tree,
so that a name two modules declare counts as the index counts it; docstrings are read only from the Lean files that
differ, and from those that declare a name the index of --head has and the base's has not.

It checks declaration pages only. A module docstring, the first `/-!` block, reaches a page only as its `# ` heading,
and only when that heading holds no math (generate_wiki.page_title). Folder pages are out of scope: the titles their
lists show are the pages' own headings, checked here, but the folder page of a new module also takes section headings
from the module's later `/-! ## …` blocks (generate_wiki.module_groups), which `graph_batch.py make` checks and this
check does not.

Run it with a Python that has Autoform installed and the site's Markdown (scripts/requirements-blueprint.txt), as
graph_batch.py.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import sys
import tempfile
from pathlib import Path
from typing import NamedTuple

if __package__:
    from . import generate_wiki as wiki
    from . import graph_batch as batch
    from . import sync_wiki as sync
else:
    import generate_wiki as wiki
    import graph_batch as batch
    import sync_wiki as sync


class Docstrings(NamedTuple):
    """What changed_docstrings finds."""

    # The articles to check, in file and line order, and the number of Lean files that differ.
    targets: list
    files: int
    # The modules in a folder with no subject that only a `Place:` line would place, checked as placed, and the
    # modules there older than the last batch whose docstrings the check reads, which get no pages.
    unplaced: list[str]
    pageless: list[str]


def lean_files(base: str, head: str) -> list[str]:
    """The Lean sources the index reads (sync_wiki.lean_source) that differ between commits *base* and *head*, by their
    path from the repository's root."""
    found = sync.git("diff", "--name-only", "--no-renames", "-z", base, head, "--")
    return sorted({path for raw in found.split(b"\0") if raw and sync.lean_source(path := os.fsdecode(raw))})


def placed_taxonomy(start: str | None, base: str, head: str, indexes: tuple,
                    modules: set[str]) -> tuple[dict, list[str], list[str]]:
    """The taxonomy the sync of the next batch reads, which starts at *start*, where the last batch ended (None when
    none surely did, see window_start), and takes *head*: --head's, with the placement plan the batch makes applied, for
    no pull request description (graph_batch.placement_plan, edit_placements), from *start*, else from *base*. Of
    *modules*, those whose docstrings the check reads, each that it leaves in a folder with no subject and that is new
    since *start*, or any such with no *start*, is placed in a field, as a `Place:` line with no topic places it; the
    others there are older than the last batch and get no pages. Returns the taxonomy and those two lists. *indexes* are
    the Lean indexes of *start* (else *base*) and *head*."""
    text = batch.blob(head, batch.TAXONOMY_PATH)
    data = json.loads(text) if text is not None else None
    if not (isinstance(data, dict) and isinstance(data.get("subjects"), dict)
            and isinstance(data.get("placements"), dict)):
        raise SystemExit(f"{head[:12]}:{batch.TAXONOMY_PATH} is no taxonomy with subjects and placements")
    plan = batch.placement_plan(start or base, head, {}, indexes)
    taxonomy = json.loads(batch.edit_placements(text.decode("utf-8"), *plan.edits()))
    new = {module for module, subject in plan.unplaced if subject is None}
    unplaced = sorted(module for module in modules if batch.placement_of(module, taxonomy["placements"]) is None
                      and batch.subject_of(module, taxonomy) is None)
    placed = [module for module in unplaced if start is None or module in new]
    # Any field does: a page's text depends on its module's place only for the title of a module's one article, which
    # a placement with no topic takes from the module (default_title), and a `Place:` line's topic holds no math the
    # site's check would find (parse_place).
    to = min(batch.fields_of(taxonomy))
    for module in placed:
        taxonomy["placements"][module] = {"to": to, "title": batch.default_title(head, module)}
    return taxonomy, placed, [module for module in unplaced if module not in placed]


def window_start(base: str, head: str) -> str | None:
    """Where the next batch starts: where the last batch merged into the first-parent history of the merge base *base*,
    the main the branch took in, ended, its `Graph-sync-through:` commit (graph_batch.last_batch). None when no batch
    has merged there, or when the last batch on --head's first-parent history is neither that batch nor an earlier one
    that landed on that main: a batch only the branch holds says nothing of where main's next batch starts."""
    on_main, own = batch.last_batch(base), batch.last_batch(head)
    if on_main is None:
        return None
    if own in (None, on_main) or batch.is_ancestor(own[0], base) and batch.is_ancestor(own[2], on_main[2]):
        return on_main[2]
    return None


def articles(tree: Path, paths: set[str], index, taxonomy: dict) -> tuple[dict, set[str]]:
    """The articles generate_wiki reads from the files *paths* of the Lean under *tree*, whose Lean index is *index*, by
    their Lean name (sync_wiki.declaration_key), and the names of those that are deprecated. A file's articles depend
    only on the file, the index and the taxonomy, so only those files are read."""
    with tempfile.TemporaryDirectory(prefix="atlas-docstrings-") as folder:
        root = Path(folder).resolve()
        for path in paths:
            if (tree / path).is_file():
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(tree / path, root / path)
        with sync.relocated(root=root):
            found = [target for library in wiki.LIBRARIES for target in wiki.load_library(library, index, taxonomy)[0]]
            keyed = {key: target for target in found if (key := sync.declaration_key(target))}
            return keyed, {key for key, target in keyed.items() if sync.deprecated(target)}


def changed_docstrings(base: str, head: str) -> Docstrings:
    """The articles of commit *head* whose docstring is new or changed since commit *base* (see the module docstring),
    with the modules placed only for the check and those that get no pages."""
    from autoform_cli.lean import index_project

    paths = lean_files(base, head)
    if not paths:
        return Docstrings([], 0, [], [])
    with tempfile.TemporaryDirectory(prefix="atlas-docstrings-") as folder:
        old_tree, new_tree = Path(folder).resolve() / "base", Path(folder).resolve() / "head"
        for tree, commit in ((old_tree, base), (new_tree, head)):
            # A tree with no Lean at all is still one.
            tree.mkdir()
            sync.extract_tree(commit, tree, sync.lean_source)
        old_index = index_project(old_tree, exclude_roots=sync.EXCLUDED)
        new_index = index_project(new_tree, exclude_roots=sync.EXCLUDED)
        # A name the base's index lacks is new wherever it is declared, as when a branch removes one of two modules
        # that declare it.
        added = {declaration.path.as_posix() for name, declaration in new_index.declarations.items()
                 if name not in old_index.declarations}
        read = set(paths) | added
        # The next batch places what is new since the last batch ended, which may be well before the merge base.
        start = window_start(base, head)
        start_index = old_index if start in (None, base) else batch.lean_index(start)
        modules = {module for path in read if (module := batch.library_module(path))}
        taxonomy, unplaced, pageless = placed_taxonomy(start, base, head, (start_index, new_index), modules)
        new, new_deprecated = articles(new_tree, read, new_index, taxonomy)
        # Each of them as the base had it, wherever the base declared it.
        moved = {old_index.declarations[key].path.as_posix() for key in new if key in old_index.declarations}
        old, old_deprecated = articles(old_tree, set(paths) | moved, old_index, taxonomy)
    changed = [target for key, target in new.items() if key not in new_deprecated
               and (key not in old or key in old_deprecated
                    or sync.docstring_digest(old[key]) != sync.docstring_digest(target))]
    changed.sort(key=lambda target: (sync.module_file(target), target.line))
    checked = {"/".join(target.module) for target in changed}
    return Docstrings(changed, len(paths), [module for module in unplaced if module in checked], pageless)


def findings(target) -> tuple[list[str], list[str]]:
    """What graph_batch.math_findings finds on the page the sync writes for *target* (sync_wiki.page_text): the text
    around each math delimiter that does not pair, and around each math span that opens or closes on a space."""
    # The page's text depends on nothing of its place in the wiki.
    target.path = wiki.ROADMAP / f"{target.slug}.md"
    return batch.math_findings(sync.page_text(target)[0])


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n", 1)[0])
    parser.add_argument("--base", default="origin/main",
                        help="the branch the changes go into (default: origin/main); compared from its merge base")
    parser.add_argument("--head", default="HEAD", help="the commit to check (default: HEAD)")
    args = parser.parse_args(argv)
    try:
        head = sync.git("rev-parse", "--verify", "--end-of-options", f"{args.head}^{{commit}}").decode().strip()
        base = sync.git("merge-base", "--end-of-options", args.base, head).decode().strip()
        found = changed_docstrings(base, head)
    except (sync.GitError, batch.BatchError, ValueError, SystemExit) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2
    refused = doubtful = 0
    for target in found.targets:
        unpaired, spaced = findings(target)
        where = f"{sync.module_file(target)}:{target.line}: {target.lean}"
        for text in unpaired:
            print(f"{where}: a math delimiter that does not pair, which fails the site's build: “{text}”")
        for text in spaced:
            print(f"{where}: warning: a math span that opens or closes on a space, which the site shows as typed: "
                  f"“{text}”")
        refused += bool(unpaired)
        doubtful += bool(spaced)
    for module in found.unplaced:
        print(f"note: {module} has no place yet: its folder has no subject, so the batch gives its declarations pages "
              "only if a `Place:` line places it, in this pull request's description or an earlier one's since the "
              "last batch, as CONTRIBUTING.md asks; its docstrings are checked as if one does")
    for module in found.pageless:
        print(f"note: {module} gets no pages: its folder has no subject, and the batch places no module older than "
              "the last batch; its docstrings are not checked")
    many = len(found.targets) != 1
    print(f"{len(found.targets)} docstring{'s' * many} added or changed in {found.files} Lean "
          f"file{'s' * (found.files != 1)} since {base[:12]}: {refused} with a math delimiter that does not pair, "
          f"{doubtful} with a math span on a space.")
    if refused:
        print("The graph-sync batch stops on such a page. Inside a list item, a line that starts with `+` or `-` "
              "starts a nested list and splits the formula: end the line before it with the operator. Put a `$$…$$` "
              "display on lines of its own, with a blank line before and after it, no space just inside the `$` signs "
              "of a math span, and a `$` that is no delimiter in code.")
    elif doubtful:
        print("Write `$G$ =`, not `$G = $`, and put a `$` that is no delimiter in code.")
    return 1 if refused else 0


if __name__ == "__main__":
    sys.exit(main())
