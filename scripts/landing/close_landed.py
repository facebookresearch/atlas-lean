#!/usr/bin/env python3
"""Close the pull requests whose change is on main, but which GitHub leaves open.

    python3 -I scripts/landing/close_landed.py

Each row of landed-prs.tsv gives a pull request whose whole change is on main, its head, the commit it landed as, and a
note, which is empty or says in one sentence what is different there. If main had the content already, the commit is
`-`, and the note says where it is. Before its first request, the script checks the form of every row, and that there
are at most MOST. Then it goes through the whole list. It comments on a pull request and closes it only if:

- the pull request is open and not a draft, its head is the listed one, and nobody has ever reopened it;
- the commit, unless it is `-`, is on main and has one parent.

If the head moves during the close, it reopens the pull request, and never touches it again. A run closes at most
CLOSES pull requests. It stops at an answer from GitHub that it doesn't expect, and the next run goes on from there.
Needs `gh` and GH_TOKEN.
"""

import json
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import NamedTuple

LIST = Path(__file__).with_name("landed-prs.tsv")
REPO = "repos/facebookresearch/atlas-lean"
# A note has at most 600 characters, and no mention, link or number of a pull request. After `-` there must be one.
ROW = re.compile(r"([1-9][0-9]*)\t([0-9a-f]{40})\t([0-9a-f]{40}|-(?=\t\S))\t"
                 r"((?!.*(?:@|://|www\.|\]\(|#\d|GH-\d))[^\t]{,600})")
# The list may have this many rows, so that one landing can't close many pull requests at once. A longer list also needs
# a higher number here.
MOST = 59
CLOSES = 25
FIELDS = """state isDraft headRefOid comments(last: 5) { nodes { body } }
timelineItems(itemTypes: [REOPENED_EVENT], first: 1) { nodes { __typename } }"""


class Row(NamedTuple):
    pr: str
    head: str
    commit: str
    note: str


def read_list() -> list[Row]:
    """The rows of the list. It exits at the first malformed one, and if there are more than MOST."""
    rows = []
    for number, line in enumerate(LIST.read_text(encoding="utf-8").splitlines()[1:], 2):
        form = ROW.fullmatch(line)
        if not form or not form[4].isprintable():
            sys.exit(f"{LIST.name}: line {number} is malformed")
        rows.append(Row(*form.groups()))
    if len(rows) > MOST:
        sys.exit(f"{LIST.name}: more than {MOST} rows")
    return rows


def gh(*args: str) -> dict:
    """GitHub's answer to `gh api`."""
    return json.loads(subprocess.run(["gh", "api", *args], check=True, stdout=subprocess.PIPE).stdout)


def write(*args: str) -> dict:
    """GitHub's answer to a change, then a second's pause."""
    answer = gh(*args)
    time.sleep(1)
    return answer


def pulls(rows: list[Row]) -> list[dict]:
    """Each row's pull request as it is now."""
    fields = " ".join(f"p{row.pr}: pullRequest(number: {row.pr}) {{ {FIELDS} }}" for row in rows)
    query = f'query {{ repository(owner: "facebookresearch", name: "atlas-lean") {{ {fields} }} }}'
    found = gh("graphql", "-f", f"query={query}")["data"]["repository"]
    return [found[f"p{row.pr}"] for row in rows]


def due(row: Row, pull: dict) -> bool:
    """Whether the pull request is open at the listed head, is not a draft and was never reopened."""
    return (pull["state"] == "OPEN" and not pull["isDraft"] and pull["headRefOid"] == row.head
            and pull["timelineItems"]["nodes"] == [])


def landed(commit: str) -> bool:
    """Whether the commit is on main and has one parent."""
    found = gh(f"{REPO}/compare/main...{commit}")
    base = found["merge_base_commit"]
    return found["status"] in ("behind", "identical") and base["sha"] == commit and len(base["parents"]) == 1


def set_state(row: Row, state: str) -> dict:
    """The row's pull request, just closed or reopened."""
    pull = write(f"{REPO}/pulls/{row.pr}", "-X", "PATCH", "-f", f"state={state}")
    if pull["state"] != state:
        sys.exit(f"#{row.pr}: GitHub left it {pull['state']}")
    print(f"#{row.pr}: {state}")
    return pull


def close(row: Row) -> bool:
    """Close the row's pull request if it may be closed, and say whether it did."""
    if row.commit == "-":
        found = "The content of this change is already on main."
    elif landed(row.commit):
        found = f"This change has landed on main as {row.commit}."
    else:
        print(f"#{row.pr}: left alone, as {row.commit} is not a commit on main with one parent")
        return False
    comment = f"{found} {row.note}".rstrip()
    [pull] = pulls([row])
    if due(row, pull) and comment not in [old["body"] for old in pull["comments"]["nodes"]]:
        write(f"{REPO}/issues/{row.pr}/comments", "-f", f"body={comment}")
        [pull] = pulls([row])
    if not due(row, pull):
        return False
    if set_state(row, "closed")["head"]["sha"] != row.head:  # a push came in between
        set_state(row, "open")
    return True


def main() -> None:
    rows = read_list()
    closed = 0
    for start in range(0, len(rows), 100):
        batch = rows[start:start + 100]
        for row, pull in zip(batch, pulls(batch)):
            if due(row, pull) and close(row):
                closed += 1
                if closed == CLOSES:
                    return


if __name__ == "__main__":
    main()
