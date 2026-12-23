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
- any other merge of two parents, a merge of integrated trees: what each commit of its second parent's own
  first-parent line after its first parent gives by these same rules, except that, on that line:
  - a merge whose other parents are all already on the outer merge's first parent's history (main merged back into
    the tree line, such as push 22's f7a6f725) gives nothing, as every pull request it brings is listed from main's
    own first-parent line;
  - a merge of trees of two parents whose first parent is one of main's states, on the outer merge's first parent's
    own first-parent history, gives what its second parent's line gives after its first parent, without what main
    has, by these rules: a landing onto an older main, cut and carried, such as C26b's 8074bec4, which carries
    9f2fa861, itself a landing onto main 8891e111, onto main e8884ae5;
  - any other merge of two parents gives nothing when no commit it brings (of its second parent's, none its first
    parent or main has) is a pull request's merge or squash by the rules above, as for an internal landing
    (`Merge: …`, the batch merger's merge of one reviewed change onto the line) or a newer integration main merged
    into the line;
  - any other merge of trees stops the list (NestedTree), rather than leave out a pull request it brings;
- any other merge, of more than two parents, which would merge several lines of trees at once: it stops the list;
- any other commit: nothing.
A pull request merged twice is listed twice. The list gives the merges history holds, not the changes that survive:
a pull request a later commit reverts is listed still, as #31138, #31246, #32660 and #34845, which the carry that
landed them in e0bdd9c5..414712a7 reverts, so being listed does not show that its `Place:` and `Graph:` lines still
apply. Check that each squash's <commit> is the pull request's head that the
integration's log names. graph_batch.read_merged takes the same entries from git (merged_entries) and refuses a list
that is not exactly them.
"""

import functools
import json
import re
import subprocess
import sys

MERGE = re.compile(r"Merge pull request #(\d+) from \S+")
SQUASH = re.compile(r"Squashes #(\d+) at [0-9a-f]{7,40}")
REVIEW_FIX = "review fixes applied by atlas reviewers:"
BRANCH = "Merge branch "


class NestedTree(ValueError):
    """A merge of integrated trees no list reads (merged_entries): one of more than two parents on the first-parent
    history, or one on the line of trees another merges, but a landing onto an older main carried or one that brings no
    pull request."""


def git(*args: str, data: str | None = None) -> str:
    return subprocess.run(["git", *args], input=data, check=True, capture_output=True, encoding="utf-8",
                          errors="replace").stdout


def first_parents(older: str, newer: str, run=git, *also: str) -> list[tuple[str, list[str], str]]:
    """The commits of *newer*'s first-parent history that *older*, and each of *also*, lack, oldest first: name,
    parents, first line. In topological order: kits date commits out of order, and git's walk in date order stops
    before it has marked every commit *older* holds (main's kit 4cd29b1d, `Merge 19 changes onto 3111f6c6e26a`, whose
    line gave 103 commits, 84 of them on main already, instead of its 19)."""
    return [(commit, parents.split(), subject) for commit, parents, subject in
            (line.split("\t", 2) for line in run("log", "--first-parent", "--topo-order", "--reverse",
                                                 "--format=%H%x09%P%x09%s", newer, "--not", older,
                                                 *also).splitlines())]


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


def brings_no_pull_request(parents: list[str], main: str, run=git) -> bool:
    """Whether a merge of trees with *parents*, on a line of trees whose outer merge's first parent is *main*, brings
    no pull request (merged_entries): none of the commits of its second parent's that neither its first parent nor
    *main* has is a pull request's merge or squash by its parents and subject (landed). In topological order, as
    first_parents walks, so that git marks every commit *main* holds before it lists any."""
    brought = (line.partition("\t") for line in
               run("log", "--topo-order", "--format=%P%x09%s", parents[1], "--not", parents[0], main).splitlines())
    return not any((landed(commits.split(), subject) or (None,))[0] in ("merge", "squash")
                   for commits, _, subject in brought)


def merged_entries(base: str, head: str, run=git) -> list[tuple[int, str, str, str | None]]:
    """The pull requests merged after *base*, up to *head*, by the rules of this module's docstring, oldest first: each
    as its number, its commit, its kind (merge, fix-merge or squash) and the merge of trees whose line holds it, or None
    for one on *head*'s first-parent history. *run* runs git and gives what it prints. NestedTree for a merge of trees
    of more than two parents on that history, and for one on the line of trees another merges, but a carried
    landing or one that brings no pull request (brings_no_pull_request)."""
    found = []  # (number, commit, its second parent, or None for a squash, the merge of trees)
    states = functools.cache(lambda main: frozenset(run("rev-list", "--first-parent", main).split()))

    def line_of_trees(commit: str, main: str, newer: str) -> None:
        """What the line of trees *newer* gives, without what *main*, the first parent of *commit*, the merge of trees
        on *head*'s first-parent history, has: each carried landing's own line where it stands, walked depth first
        with a stack of lines rather than by recursion, so that no depth meets Python's limit."""
        lines = [iter(first_parents(main, newer, run))]
        while lines:
            if (item := next(lines[-1], None)) is None:
                lines.pop()
                continue
            inner, inner_parents, inner_subject = item
            inner_kind, inner_number = landed(inner_parents, inner_subject) or (None, None)
            if inner_kind == "trees" and not run("rev-list", "-n", "1", *inner_parents[1:], "--not", main).strip():
                continue  # Main merged back into the tree line: what it brings is listed from main's own line.
            if inner_kind == "trees" and len(inner_parents) == 2 and inner_parents[0] in states(main):
                lines.append(iter(first_parents(*inner_parents, run, main)))  # a landing onto an older main, carried
            elif inner_kind == "trees" and len(inner_parents) == 2 and brings_no_pull_request(inner_parents, main, run):
                continue  # It brings no pull request: an internal landing, or a newer integration main.
            elif inner_kind == "trees":
                raise NestedTree(f"{inner} (`{inner_subject[:80]}`) merges trees on the line of trees that "
                                 f"{commit} merges: a list reads no merge of trees within another, but a landing onto "
                                 "an older main carried or one that brings no pull request")
            elif inner_kind:
                found.append((inner_number, inner, inner_parents[1] if inner_kind == "merge" else None, commit))
    for commit, parents, subject in first_parents(base, head, run):
        kind, number = landed(parents, subject) or (None, None)
        if kind == "trees" and len(parents) > 2:
            raise NestedTree(f"{commit} (`{subject[:80]}`) merges {len(parents) - 1} lines of trees at once: a list "
                             "reads a merge of trees of two parents alone, and would leave out every line but one")
        if kind == "trees":
            line_of_trees(commit, parents[0], parents[1])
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
