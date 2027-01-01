#!/usr/bin/env python3
"""Close the pull requests whose change is on main, but which GitHub leaves open.

    python3 -I scripts/landing/close_landed.py

Each row of landed-prs.tsv gives a pull request whose whole change is on main, its head, the commit it landed as, and a
note, which is empty or says in one sentence what is different there. If main had the content already, the commit is
`-`, and the note says where it is. Before its first request, the script checks the form of every row, and that there
are at most MOST. Then it looks at the list from the top, as far as this run needs it. It comments on a pull request and
closes it only if:

- the pull request is open and not a draft, its head is the listed one, and nobody has ever reopened it;
- the commit, unless it is `-`, is on main and has one parent.

If the head moves during the close, it reopens the pull request, and never touches it again. The first FIRST rows go
alone: the others follow an hour after the last of them was closed or reopened, and wait as long as none was. Once
REOPENED pull requests were reopened after the script's comment, it closes nothing more until the list or this file is
changed. A run closes at most CLOSES pull requests. It stops at an answer from GitHub that it doesn't expect, and the
next run goes on from there. Needs `gh` and GH_TOKEN.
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
MOST = 9031  # The list has this many rows. A longer one also needs a higher number here, so that its reviewer sees it.
CLOSES = 50
FIRST = 5
PAUSE = 60 * 60  # seconds
REOPENED = 10
SINCE = "2026-12-31"  # No run was before this day.
MINUTES = 8  # No close starts later than this, so that the workflow's limit of ten minutes cuts none off.
FIELDS = """state isDraft headRefOid closedAt
timelineItems(itemTypes: [REOPENED_EVENT], first: 1) { nodes { ... on ReopenedEvent { createdAt } } }"""
COMMENTS = "comments(last: 20) { nodes { body } }"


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


def pulls(rows: list[Row], fields: str = FIELDS) -> list[dict]:
    """Each row's pull request as it is now, 100 a query. GitHub refuses queries without a pause between them, and all
    workflows share 1,000 points an hour. A query costs one for every 100 lists of comments or events in it, so only
    those that need the comments ask for them."""
    found = []
    for start in range(0, len(rows), 100):
        if start:
            time.sleep(1)
        batch = rows[start:start + 100]
        asked = " ".join(f"p{row.pr}: pullRequest(number: {row.pr}) {{ {fields} }}" for row in batch)
        query = f'query {{ repository(owner: "facebookresearch", name: "atlas-lean") {{ {asked} }} }}'
        answer = gh("graphql", "-f", f"query={query}")["data"]["repository"]
        found += [answer[f"p{row.pr}"] for row in batch]
    return found


def due(row: Row, pull: dict) -> bool:
    """Whether the pull request is open at the listed head, is not a draft and was never reopened."""
    return (pull["state"] == "OPEN" and not pull["isDraft"] and pull["headRefOid"] == row.head
            and pull["timelineItems"]["nodes"] == [])


def changed(pull: dict) -> str:
    """When the pull request was closed, or first reopened: GitHub drops the date of the close when that happens. It's
    empty for one that never was."""
    return max([pull["closedAt"] or "", *(event["createdAt"] for event in pull["timelineItems"]["nodes"])])


def look(rows: list[Row]) -> list[dict]:
    """The pull requests of the first rows, as far down as this run needs them: to a hundred of which at least CLOSES
    are due, and none was closed or reopened since SINCE. The script works from the top, so it hasn't got that far yet:
    every pull request that it has ever closed is in the rows above, and is counted before the next close."""
    found = []
    for start in range(0, len(rows), 100):
        if start:
            time.sleep(1)
        batch = rows[start:start + 100]
        hundred = pulls(batch)
        found += hundred
        if sum(map(due, batch, hundred)) >= CLOSES and max(map(changed, hundred)) < SINCE:
            break
    return found


def landed(commit: str) -> bool:
    """Whether the commit is on main and has one parent."""
    found = gh(f"{REPO}/compare/main...{commit}")
    base = found["merge_base_commit"]
    return found["status"] in ("behind", "identical") and base["sha"] == commit and len(base["parents"]) == 1


def comment(row: Row) -> str:
    """What the script writes on the row's pull request."""
    landing = f"This change has landed on main as {row.commit}."
    found = "The content of this change is already on main." if row.commit == "-" else landing
    return f"{found} {row.note}".rstrip()


def commented(row: Row, pull: dict) -> bool:
    """Whether the script's comment is among the pull request's last ones."""
    return comment(row) in [old["body"] for old in pull["comments"]["nodes"]]


def set_state(row: Row, state: str) -> dict:
    """The row's pull request, just closed or reopened."""
    pull = write(f"{REPO}/pulls/{row.pr}", "-X", "PATCH", "-f", f"state={state}")
    if pull["state"] != state:
        sys.exit(f"#{row.pr}: GitHub left it {pull['state']}")
    print(f"#{row.pr}: {state}")
    return pull


def close(row: Row) -> bool:
    """Close the row's pull request if it may be closed, and say whether it did."""
    if row.commit != "-" and not landed(row.commit):
        print(f"#{row.pr}: left alone, as {row.commit} is not a commit on main with one parent")
        return False
    [pull] = pulls([row], f"{FIELDS} {COMMENTS}")
    if due(row, pull) and not commented(row, pull):
        write(f"{REPO}/issues/{row.pr}/comments", "-f", f"body={comment(row)}")
        [pull] = pulls([row])
    if not due(row, pull):
        return False
    if set_state(row, "closed")["head"]["sha"] != row.head:  # a push came in between
        set_state(row, "open")
    return True


def main() -> None:
    end = time.monotonic() + MINUTES * 60
    rows = read_list()
    found = look(rows)
    again = [row for row, pull in zip(rows, found) if pull["timelineItems"]["nodes"]]
    reopened = [f"#{row.pr}" for row, pull in zip(again, pulls(again, COMMENTS)) if commented(row, pull)]
    if len(reopened) >= REOPENED:
        sys.exit(f"stopped, as these were reopened after the script's comment: {' '.join(reopened)}")
    lately = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - PAUSE))
    last = max(map(changed, found[:FIRST]), default="")
    closed = 0
    for place, (row, pull) in enumerate(zip(rows, found)):
        pause = place == FIRST and (closed or not last or last > lately)
        if pause or closed == CLOSES or time.monotonic() > end:
            return
        if due(row, pull):
            closed += close(row)


if __name__ == "__main__":
    main()
