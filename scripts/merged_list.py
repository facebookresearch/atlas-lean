#!/usr/bin/env python3
"""Print the merged-PR list that `graph_batch.py make --merged` and `verify --merged` read (graph_batch.read_merged):
the pull requests merged after BASE, up to HEAD, from git's history alone, oldest first.

    python3 scripts/merged_list.py BASE HEAD > merged.json

Each commit of HEAD's first-parent history after BASE gives: a merge queue's merge, `Merge pull request #N from …`,
that pull request (kind merge, or fix-merge when its second parent is a review fix: a commit of one parent whose
message starts `review fixes applied by atlas reviewers:`); a commit of one parent whose first line is
`Squashes #N at <commit>`, or the merge queue's merge's, that pull request (kind squash); and any other merge, such as
one of integrated trees, the merge queue's merges on its second parent's own first-parent line after its first parent
(kind merge or fix-merge). A pull request merged twice is listed twice. Check that each squash's <commit> is the pull
request's head that the integration's log names.
"""

import json
import re
import subprocess
import sys

MERGE = re.compile(r"Merge pull request #(\d+) from \S+")
SQUASH = re.compile(r"Squashes #(\d+) at [0-9a-f]{7,40}")
REVIEW_FIX = "review fixes applied by atlas reviewers:"


def git(*args: str, data: str | None = None) -> str:
    return subprocess.run(["git", *args], input=data, check=True, capture_output=True, encoding="utf-8",
                          errors="replace").stdout


def first_parents(older: str, newer: str) -> list[tuple[str, list[str], str]]:
    """The commits of *newer*'s first-parent history that *older* lacks, oldest first: name, parents, first line."""
    return [(commit, parents.split(), subject) for commit, parents, subject in
            (line.split("\t", 2) for line in git("log", "--first-parent", "--reverse", "--format=%H%x09%P%x09%s",
                                                   f"{older}..{newer}").splitlines())]


def review_fixes(commits: set[str]) -> set[str]:
    """The commits among *commits* that are review fixes: one parent, and a message that starts as REVIEW_FIX says."""
    fields = git("log", "--no-walk=unsorted", "--stdin", "--format=%H%x00%P%x00%B%x00",
                 data="".join(f"{commit}\n" for commit in sorted(commits))).split("\0") if commits else []
    return {fields[at].strip() for at in range(0, len(fields) - 2, 3)
            if len(fields[at + 1].split()) == 1 and fields[at + 2].startswith(REVIEW_FIX)}


def merged_list(base: str, head: str) -> dict:
    head = git("rev-parse", "--verify", f"{head}^{{commit}}").strip()
    found = []  # (number, commit, its second parent, or None for a squash)
    for commit, parents, subject in first_parents(base, head):
        if len(parents) > 1 and (match := MERGE.match(subject)):
            found.append((int(match[1]), commit, parents[1]))
        elif len(parents) == 1 and (match := SQUASH.match(subject) or MERGE.match(subject)):
            found.append((int(match[1]), commit, None))
        elif len(parents) > 1:
            found.extend((int(match[1]), inner, inner_parents[1])
                         for inner, inner_parents, inner_subject in first_parents(parents[0], parents[1])
                         if len(inner_parents) > 1 and (match := MERGE.match(inner_subject)))
    fixes = review_fixes({second for _, _, second in found if second})
    return {"schema": "atlas-merged/v1", "head": head, "merged": [
        {"number": number, "commit": commit,
         "kind": "squash" if second is None else "fix-merge" if second in fixes else "merge"}
        for number, commit, second in found]}


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: merged_list.py BASE HEAD")
    print(json.dumps(merged_list(*sys.argv[1:]), indent=1))
