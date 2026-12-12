#!/usr/bin/env python3
"""Print the merged-PR list that `graph_batch.py make --merged` and `verify --merged` read (graph_batch.read_merged):
the pull requests merged after BASE, up to HEAD, from git's history alone, oldest first.

    python3 scripts/landing/merged_list.py BASE HEAD > merged.json

Each commit of HEAD's first-parent history after BASE gives, by its parents and its first line (merged_entries):
- a merge queue's merge, two parents or more and `Merge pull request #N from …`: that pull request, kind merge, or
  fix-merge when its second parent is a review fix, a commit of one parent whose message starts
  `review fixes applied by atlas reviewers:`;
- a commit of one parent whose first line is `Squashes #N at <commit>`, or the merge queue's merge's: that pull
  request, kind squash;
- a merge whose first line starts `Merge branch `: nothing;
- any other merge, a merge of integrated trees: what each commit of its second parent's own first-parent line after
  its first parent gives by these same rules, except that a merge on that line whose other parents are all already on
  the outer merge's first parent's history (main merged back into the tree line, such as push 22's f7a6f725) gives
  nothing, as every pull request it brings is listed from main's own first-parent line; any other merge of trees
  within a merge of trees stops the list (NestedTree);
- any other commit: nothing.
A pull request merged twice is listed twice. Check that each squash's <commit> is the pull request's head that the
integration's log names. graph_batch.read_merged takes the same entries from git (merged_entries) and refuses a list
that is not exactly them.
"""

import json
import re
import subprocess
import sys

MERGE = re.compile(r"Merge pull request #(\d+) from \S+")
SQUASH = re.compile(r"Squashes #(\d+) at [0-9a-f]{7,40}")
REVIEW_FIX = "review fixes applied by atlas reviewers:"
BRANCH = "Merge branch "


class NestedTree(ValueError):
    """A merge of integrated trees on the line of trees another merges, which no list reads (merged_entries)."""


def git(*args: str, data: str | None = None) -> str:
    return subprocess.run(["git", *args], input=data, check=True, capture_output=True, encoding="utf-8",
                          errors="replace").stdout


def first_parents(older: str, newer: str, run=git) -> list[tuple[str, list[str], str]]:
    """The commits of *newer*'s first-parent history that *older* lacks, oldest first: name, parents, first line."""
    return [(commit, parents.split(), subject) for commit, parents, subject in
            (line.split("\t", 2) for line in run("log", "--first-parent", "--reverse", "--format=%H%x09%P%x09%s",
                                                 f"{older}..{newer}").splitlines())]


def review_fixes(commits: set[str], run=git) -> set[str]:
    """The commits among *commits* that are review fixes: one parent, and a message that starts as REVIEW_FIX says."""
    fields = run("log", "--no-walk=unsorted", "--stdin", "--format=%H%x00%P%x00%B%x00",
                 data="".join(f"{commit}\n" for commit in sorted(commits))).split("\0") if commits else []
    return {fields[at].strip() for at in range(0, len(fields) - 2, 3)
            if len(fields[at + 1].split()) == 1 and fields[at + 2].startswith(REVIEW_FIX)}


def landed(parents: list[str], subject: str) -> tuple[str, int | None] | None:
    """What a commit of first-parent history with *parents* and the first line *subject* gives (merged_entries): a
    pull request's merge or squash, with its number; a merge of trees; or None."""
    if len(parents) > 1:
        if match := MERGE.match(subject):
            return "merge", int(match.group(1))
        return None if subject.startswith(BRANCH) else ("trees", None)
    if match := SQUASH.match(subject) or MERGE.match(subject):
        return "squash", int(match.group(1))
    return None


def merged_entries(base: str, head: str, run=git) -> list[tuple[int, str, str, str | None]]:
    """The pull requests merged after *base*, up to *head*, by the rules of this module's docstring, oldest first: each
    as its number, its commit, its kind (merge, fix-merge or squash) and the merge of trees whose line holds it, or None
    for one on *head*'s first-parent history. *run* runs git and gives what it prints. NestedTree for a merge of trees
    on the line of trees another merges."""
    found = []  # (number, commit, its second parent, or None for a squash, the merge of trees)
    for commit, parents, subject in first_parents(base, head, run):
        kind, number = landed(parents, subject) or (None, None)
        if kind == "trees":
            for inner, inner_parents, inner_subject in first_parents(parents[0], parents[1], run):
                inner_kind, inner_number = landed(inner_parents, inner_subject) or (None, None)
                if inner_kind == "trees" and not run("rev-list", "-n", "1", *inner_parents[1:], "--not", parents[0]).strip():
                    continue  # Main merged back into the tree line: what it brings is listed from main's own line.
                if inner_kind == "trees":
                    raise NestedTree(f"{inner} (`{inner_subject[:80]}`) merges trees on the line of trees that "
                                     f"{commit} merges: a list reads no merge of trees within another")
                if inner_kind:
                    found.append((inner_number, inner, inner_parents[1] if inner_kind == "merge" else None, commit))
        elif kind:
            found.append((number, commit, parents[1] if kind == "merge" else None, None))
    fixes = review_fixes({second for _, _, second, _ in found if second}, run)
    return [(number, commit, "squash" if second is None else "fix-merge" if second in fixes else "merge", trees)
            for number, commit, second, trees in found]


def merged_list(base: str, head: str) -> dict:
    head = git("rev-parse", "--verify", f"{head}^{{commit}}").strip()
    return {"schema": "atlas-merged/v1", "head": head, "merged": [
        {"number": number, "commit": commit, "kind": kind} for number, commit, kind, _ in merged_entries(base, head)]}


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: merged_list.py BASE HEAD")
    try:
        listing = merged_list(*sys.argv[1:])
    except NestedTree as error:
        sys.exit(f"merged_list.py: {error}")
    print(json.dumps(listing, indent=1))
