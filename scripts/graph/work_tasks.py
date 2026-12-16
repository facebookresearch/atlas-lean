#!/usr/bin/env python3
"""Write tasks.json.gz, the job list, from CI's `work-lists`: work-list.json and graph-tasks.json.

    python3 scripts/graph/work_tasks.py --list work-list.json --nodes graph-tasks.json --commit SHA \
        --commit-date ISO --output tasks.json.gz
    python3 scripts/graph/work_tasks.py --check tasks.json.gz

The CI build of main uploads the two lists as Autoform prints them (.github/workflows/ci.yml): work-list.json,
`autoform work list --json` (LIST_SCHEMA), and graph-tasks.json, `autoform work nodes --json` (NODES_SCHEMA). Neither
names its commit: --commit and --commit-date give the commit CI built and its date, with its offset. Both lists
record the graph's `source_revision`, which has to be the same. docs/contributing/picking-work.md#the-job-list gives
the output: one gzipped JSON object (SCHEMA) with the commit, its date, when it was built, `tasks` (article id, node,
phase, Lean declarations, area) and `nodes` (node id, area), where an area is the node's folder, its id without the
last part. The lists are refused, and nothing is written, when one is not of its format, the task list is empty, a
task lacks its node, article id, ready phase or Lean declarations (only a statement still to write may), an id comes
twice, a node is in both lists, or the two lists come from different graphs. --check reads a written file back and
refuses one that is not exactly of this format. Standard library only.
"""

from __future__ import annotations

import argparse
import gzip
import json
import os
import re
import sys
from datetime import datetime, timezone

SCHEMA = "atlas-work-tasks/v1"
# The formats of CI's two lists, `autoform work list --json` and `autoform work nodes --json`.
LIST_SCHEMA = "autoform-work/v2"
NODES_SCHEMA = "autoform-work-nodes/v1"
ARTICLE_ID = re.compile(r"af_[0-9a-f]{24}")
COMMIT = re.compile(r"[0-9a-f]{40}")


class Failure(Exception):
    """Why the script stops."""


def moment(text: object) -> datetime:
    """A time with its offset, as Git and GitHub write it."""
    if not isinstance(text, str):
        raise ValueError(text)
    when = datetime.fromisoformat(text.replace("Z", "+00:00"))
    if when.tzinfo is None:
        raise ValueError(text)
    return when


def stamp(when: datetime) -> str:
    return when.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def node_id(text: object) -> bool:
    """Whether *text* can be a node id: a nonempty text on one line, without spaces around it (a `Nodes:` claim
    line must be able to spell it)."""
    return isinstance(text, str) and text != "" and text.strip() == text and not {"\n", "\r"} & set(text)


def area(node: str) -> str:
    return node.rpartition("/")[0] or node


def usable(item: object) -> bool:
    """Whether a task of `autoform work list` has what the picker reads: a node, an article id, a ready phase and
    the Lean declarations, which only a statement still to write may lack."""
    return (isinstance(item, dict) and node_id(item.get("node_id"))
            and isinstance(item.get("article_id"), str) and ARTICLE_ID.fullmatch(item["article_id"]) is not None
            and item.get("ready") is True
            and (item.get("phase"), item.get("state")) in (("statement", "can_state"), ("proof", "can_prove"))
            and isinstance(item.get("lean_targets"), list) and (item["lean_targets"] != [] or item["phase"] != "proof")
            and all(isinstance(target, dict) and isinstance(target.get("declaration"), str)
                    and target["declaration"].strip() != "" for target in item["lean_targets"]))


def list_items(work_list: object) -> list[dict]:
    """The tasks of an `autoform work list --json` list, checked (see the module docstring)."""
    if not isinstance(work_list, dict) or work_list.get("schema") != LIST_SCHEMA \
            or not isinstance(work_list.get("items"), list):
        raise Failure(f"the task list is not {LIST_SCHEMA}")
    items = work_list["items"]
    if not items:
        raise Failure("the task list lists no task")
    if not all(map(usable, items)):
        raise Failure("the task list holds a task without its node, article id, ready phase or Lean declarations")
    for key in ("node_id", "article_id"):
        if len({item[key] for item in items}) != len(items):
            raise Failure(f"the task list gives two tasks one {key}")
    return items


def load_list(path: str) -> list[dict]:
    return list_items(read_json(path))


def nodes(work_nodes: object) -> list[str]:
    """The node ids of an `autoform work nodes --json` list, each on one line and once."""
    found = work_nodes.get("items") if isinstance(work_nodes, dict) else None
    if not isinstance(found, list) or work_nodes.get("schema") != NODES_SCHEMA \
            or not all(isinstance(node, dict) and node_id(node.get("node_id")) for node in found):
        raise Failure(f"the nodes to expand are not {NODES_SCHEMA}, each with a node id on one line")
    ids = [node["node_id"] for node in found]
    if len(set(ids)) != len(ids):
        raise Failure("the nodes to expand list one node twice")
    return ids


def build(work_list: object, work_nodes: object, commit: str, commit_date: str, built_at: datetime) -> dict:
    """tasks.json from CI's two lists of *commit*, made at *commit_date*, checked (see the module docstring)."""
    if not COMMIT.fullmatch(commit):
        raise Failure(f"{commit!r} is not a full commit id")
    try:
        commit_date = stamp(moment(commit_date))
    except ValueError:
        raise Failure(f"{commit_date!r} is not a time with its offset") from None
    items, ids = list_items(work_list), nodes(work_nodes)
    revisions = {work_list.get("source_revision"), work_nodes.get("source_revision")}
    if len(revisions) != 1 or not all(isinstance(revision, str) and revision for revision in revisions):
        raise Failure("the task list and the nodes to expand do not give one graph source_revision")
    if set(ids) & {item["node_id"] for item in items}:
        raise Failure("a node is both a task and a node to expand")
    return {"schema": SCHEMA, "commit": commit, "commit_date": commit_date, "built_at": stamp(built_at),
            "tasks": [{"id": item["article_id"], "node": item["node_id"], "phase": item["phase"],
                       "lean": [target["declaration"] for target in item["lean_targets"]],
                       "area": area(item["node_id"])} for item in items],
            "nodes": [{"id": node, "area": area(node)} for node in sorted(ids)]}


def check(tasks: object) -> dict:
    """*tasks* when it is exactly of this format; the picker and the in-progress list read only such a file."""
    keys = {"schema", "commit", "commit_date", "built_at", "tasks", "nodes"}
    try:
        ok = (isinstance(tasks, dict) and set(tasks) == keys and tasks["schema"] == SCHEMA
              and isinstance(tasks["commit"], str) and COMMIT.fullmatch(tasks["commit"]) is not None
              and bool(moment(tasks["commit_date"])) and bool(moment(tasks["built_at"]))
              and isinstance(tasks["tasks"], list) and tasks["tasks"] != [] and isinstance(tasks["nodes"], list)
              and all(isinstance(task, dict) and set(task) == {"id", "node", "phase", "lean", "area"}
                      and isinstance(task["id"], str) and ARTICLE_ID.fullmatch(task["id"]) is not None
                      and node_id(task["node"]) and task["phase"] in ("statement", "proof")
                      and isinstance(task["lean"], list) and all(isinstance(name, str) and name.strip()
                                                                 for name in task["lean"])
                      and (task["lean"] != [] or task["phase"] == "statement") and task["area"] == area(task["node"])
                      for task in tasks["tasks"])
              and all(isinstance(node, dict) and set(node) == {"id", "area"} and node_id(node["id"])
                      and node["area"] == area(node["id"]) for node in tasks["nodes"]))
    except ValueError:
        ok = False
    ids = [task["id"] for task in tasks["tasks"]] if ok else []
    nodes = [task["node"] for task in tasks["tasks"]] + [node["id"] for node in tasks["nodes"]] if ok else []
    if not ok or len(set(ids)) != len(ids) or len(set(nodes)) != len(nodes):
        raise Failure(f"not a task list of the format {SCHEMA}")
    return tasks


def dump(value: dict) -> bytes:
    """*value* as gzipped JSON, the same bytes for the same value (no time in the gzip header)."""
    return gzip.compress(json.dumps(value, ensure_ascii=True, separators=(",", ":")).encode(), mtime=0)


def read_json(path: str) -> object:
    try:
        with open(path, "rb") as handle:
            data = handle.read()
        return json.loads(gzip.decompress(data) if data[:2] == b"\x1f\x8b" else data)
    except (OSError, ValueError, EOFError) as error:
        raise Failure(f"{path}: {error}") from None


def annotate(message: str) -> None:
    """In GitHub Actions, *message* as an error annotation too, escaped as GitHub reads one: anyone can read a check
    run's annotations, where a job's log may stay out of reach. Failure messages hold no pull request text."""
    if os.environ.get("GITHUB_ACTIONS") == "true":
        escaped = message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
        print(f"::error title=work-tasks::{escaped}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--list", metavar="FILE", help="work-list.json, `autoform work list --json` output")
    parser.add_argument("--nodes", metavar="FILE", help="graph-tasks.json, `autoform work nodes --json` output")
    parser.add_argument("--commit", help="the commit of main CI built")
    parser.add_argument("--commit-date", help="that commit's date, with its offset")
    parser.add_argument("--output", metavar="FILE", help="where to write tasks.json.gz")
    parser.add_argument("--check", metavar="FILE", help="only check a written tasks.json.gz")
    args = parser.parse_args(argv)
    try:
        if args.check:
            tasks = check(read_json(args.check))
            print(f"ok: {len(tasks['tasks'])} tasks and {len(tasks['nodes'])} nodes at {tasks['commit'][:12]}")
            return 0
        if not all((args.list, args.nodes, args.commit, args.commit_date is not None, args.output)):
            parser.error("--list, --nodes, --commit, --commit-date and --output go together")
        tasks = check(build(read_json(args.list), read_json(args.nodes), args.commit, args.commit_date,
                            datetime.now(timezone.utc)))
        with open(args.output, "wb") as handle:
            handle.write(dump(tasks))
    except Failure as failure:
        print(f"error: {failure}", file=sys.stderr)
        annotate(str(failure))
        return 1
    print(f"wrote {args.output}: {len(tasks['tasks'])} tasks and {len(tasks['nodes'])} nodes at {args.commit[:12]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
