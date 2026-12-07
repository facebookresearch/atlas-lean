#!/usr/bin/env python3
"""Print the merged-PR list that `graph_batch.py make --merged` and `verify --merged` read (graph_batch.read_merged):
the pull requests merged after BASE, up to HEAD, from git's history alone, oldest first.

    python3 scripts/merged_list.py BASE HEAD > merged.json

Each commit of HEAD's first-parent history after BASE gives: a merge queue's merge, `Merge pull request #N from …`,
that pull request (kind merge); a squash of one parent, `Squashes #N at <commit>`, that pull request (kind squash);
and any other merge, such as one of integrated trees, the merge queue's merges on its second parent's own first-parent
line after its first parent (kind merge). Check that each squash's <commit> is the pull request's head that the
integration's log names.
"""

import json
import re
import subprocess
import sys

MERGE = re.compile(r"Merge pull request #(\d+) from \S+")
SQUASH = re.compile(r"Squashes #(\d+) at [0-9a-f]{7,40}")


def first_parents(older: str, newer: str) -> list[tuple[str, list[str], str]]:
    """The commits of *newer*'s first-parent history that *older* lacks, oldest first: name, parents, first line."""
    output = subprocess.run(["git", "log", "--first-parent", "--reverse", "--format=%H%x09%P%x09%s",
                             f"{older}..{newer}"], check=True, capture_output=True, text=True).stdout
    return [(commit, parents.split(), subject) for commit, parents, subject in
            (line.split("\t", 2) for line in output.splitlines())]


def merged_list(base: str, head: str) -> dict:
    head = subprocess.run(["git", "rev-parse", "--verify", f"{head}^{{commit}}"], check=True, capture_output=True,
                          text=True).stdout.strip()
    merged = []
    for commit, parents, subject in first_parents(base, head):
        if len(parents) > 1 and (match := MERGE.match(subject)):
            merged.append({"number": int(match[1]), "commit": commit, "kind": "merge"})
        elif len(parents) == 1 and (match := SQUASH.match(subject)):
            merged.append({"number": int(match[1]), "commit": commit, "kind": "squash"})
        elif len(parents) > 1:
            merged.extend({"number": int(match[1]), "commit": inner, "kind": "merge"}
                          for inner, inner_parents, inner_subject in first_parents(parents[0], parents[1])
                          if len(inner_parents) > 1 and (match := MERGE.match(inner_subject)))
    return {"schema": "atlas-merged/v1", "head": head, "merged": merged}


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: merged_list.py BASE HEAD")
    print(json.dumps(merged_list(*sys.argv[1:]), indent=1))
