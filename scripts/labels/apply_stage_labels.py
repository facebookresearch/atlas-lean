#!/usr/bin/env python3
"""Apply a plan of pull request stage-label changes, as .github/workflows/pr-stage-labels.yml runs it.

The plan arrives in the environment (PLAN, PLAN_SHA256, CAP: the workflow's dispatch inputs) and is refused whole,
before any GitHub request, unless its sha256 is PLAN_SHA256, it is at most MAX_PLAN_BYTES, its lines are LF-separated
with no empty line and no final newline, every line is `<pr> <add|remove> <label>` (a pull request number of at most
seven digits, no leading zero) with one of the stage labels (STAGES, or its `stage:` form), no pull request and label
pair repeats, and it holds at most CAP lines, CAP being at most MAX_CAP: the contract of the lane's dispatch verb.
Each number must be a pull request (an issue's lines are refused). A label the repository
lacks is never created: its lines are refused. A change already true is skipped. Nothing but the stage labels the plan
names on the pull requests it lists is touched, and the output is counts only: no pull request's title, body or other
labels. The exit status is 0 when every line was applied or skipped, 1 when the plan was refused (nothing written),
2 when a GitHub answer stopped the run part way, 3 when some lines were refused."""

from __future__ import annotations

import hashlib
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

STAGES = ("awaiting-review", "awaiting-author", "needs-maintainer", "ready-to-merge", "merging",
          "awaiting-dependency", "ongoing-review", "ongoing-work")
LABEL = re.compile(r"(?:stage:)?(?:" + "|".join(re.escape(stage) for stage in STAGES) + r")")
LINE = re.compile(r"([1-9][0-9]{0,6}) (add|remove) (\S+)")  # = the dispatch verb's plan lines (lbl-dispatch r2)
DIGEST = re.compile(r"[0-9a-f]{64}")
CAP = re.compile(r"[1-9][0-9]{0,2}")
REPOSITORY = re.compile(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+")
MAX_CAP = 500
MAX_PLAN_BYTES = 60 * 1024
PACE_SECONDS = 1.0  # between two writes: GitHub limits how fast one token may change content


class Refused(Exception):
    """The plan is refused whole, before any request."""


class Stopped(Exception):
    """A GitHub answer stops the run; what was written before stays."""


def parse_plan(plan: str, plan_sha256: str, cap: str) -> list[tuple[int, str, str]]:
    """The plan's changes, (pull request, "add" or "remove", label), in its order; Refused when anything is off."""
    if not DIGEST.fullmatch(plan_sha256 or ""):
        raise Refused("plan_sha256 is not 64 lower-case hex digits")
    if hashlib.sha256(plan.encode("utf-8")).hexdigest() != plan_sha256:
        raise Refused("the plan's sha256 is not plan_sha256")
    if not CAP.fullmatch(cap or "") or int(cap) > MAX_CAP:
        raise Refused(f"cap is not a whole number from 1 to {MAX_CAP}")
    if len(plan.encode("utf-8")) > MAX_PLAN_BYTES:
        raise Refused(f"the plan is over {MAX_PLAN_BYTES} bytes")
    lines = plan.split("\n")  # LF-separated, no empty line, no final newline
    if plan == "":
        raise Refused("the plan is empty")
    changes, seen = [], set()
    for number, line in enumerate(lines, 1):
        found = LINE.fullmatch(line)
        if not found or not LABEL.fullmatch(found[3]):
            raise Refused(f"line {number} is not '<pr> <add|remove> <stage label>'")
        if (int(found[1]), found[3]) in seen:
            raise Refused(f"line {number} names a pull request and label an earlier line names")
        seen.add((int(found[1]), found[3]))
        changes.append((int(found[1]), found[2], found[3]))
    if len(changes) > int(cap):
        raise Refused(f"the plan has {len(changes)} lines, over its cap of {int(cap)}")
    return changes


class GitHub:
    """GitHub's REST API with one token; request() returns (status, decoded JSON or None)."""

    def __init__(self, token: str, repository: str, api: str = "https://api.github.com"):
        self.token, self.repository, self.api = token, repository, api.rstrip("/")

    def request(self, method: str, path: str, body: dict | None = None) -> tuple[int, object]:
        data = None if body is None else json.dumps(body).encode("utf-8")
        request = urllib.request.Request(self.api + path, data=data, method=method, headers={
            "Authorization": f"Bearer {self.token}", "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "atlas-pr-stage-labels"})
        try:
            with urllib.request.urlopen(request, timeout=30) as answer:
                text = answer.read().decode("utf-8")
                return answer.status, json.loads(text) if text else None
        except urllib.error.HTTPError as error:
            return error.code, None
        except (urllib.error.URLError, OSError, ValueError):
            return 0, None


def apply(changes: list[tuple[int, str, str]], github, pause=time.sleep) -> dict[str, dict[str, int]]:
    """Make the changes; returns {label: {"applied", "skipped", "refused": count}}; Stopped on a GitHub answer that
    leaves the run unable to go on (any status but the ones each request expects)."""
    repo = github.repository
    counts = {label: {"applied": 0, "skipped": 0, "refused": 0} for label in sorted({c[2] for c in changes})}
    exists = {}
    for label in counts:  # never create a label: a missing one refuses its lines
        status, _ = github.request("GET", f"/repos/{repo}/labels/{urllib.parse.quote(label, safe='')}")
        if status not in (200, 404):
            raise Stopped(f"reading the label {label} answered HTTP {status}")
        exists[label] = status == 200
    by_pull: dict[int, list[tuple[str, str]]] = {}
    for pull, op, label in changes:
        by_pull.setdefault(pull, []).append((op, label))
    wrote = False
    for pull in sorted(by_pull):
        status, data = github.request("GET", f"/repos/{repo}/pulls/{pull}")
        if status == 404:  # an issue, or no such number: never touched
            for _, label in by_pull[pull]:
                counts[label]["refused"] += 1
            continue
        if status != 200 or not isinstance(data, dict) or not isinstance(data.get("labels"), list):
            raise Stopped(f"reading a pull request answered HTTP {status}")
        have = {label.get("name") for label in data["labels"] if isinstance(label, dict)}
        adds = []
        for op, label in by_pull[pull]:
            if not exists[label]:
                counts[label]["refused"] += 1
            elif (op == "add") == (label in have):
                counts[label]["skipped"] += 1
            elif op == "add":
                adds.append(label)
        if adds:
            if wrote:
                pause(PACE_SECONDS)
            status, _ = github.request("POST", f"/repos/{repo}/issues/{pull}/labels", {"labels": adds})
            if status != 200:
                raise Stopped(f"adding labels answered HTTP {status}")
            wrote = True
            for label in adds:
                counts[label]["applied"] += 1
        for op, label in by_pull[pull]:
            if op == "remove" and exists[label] and label in have:
                if wrote:
                    pause(PACE_SECONDS)
                status, _ = github.request(
                    "DELETE", f"/repos/{repo}/issues/{pull}/labels/{urllib.parse.quote(label, safe='')}")
                if status not in (200, 404):
                    raise Stopped(f"removing a label answered HTTP {status}")
                wrote = True
                counts[label]["applied" if status == 200 else "skipped"] += 1
    return counts


def report(counts: dict[str, dict[str, int]], why: str = "") -> str:
    """The counts as a Markdown table, and why the run stopped or was refused, if it was."""
    lines = ["### Stage labels", "", "| Label | Applied | Skipped | Refused |", "| --- | --- | --- | --- |"]
    lines += [f"| `{label}` | {c['applied']} | {c['skipped']} | {c['refused']} |" for label, c in sorted(counts.items())]
    return "\n".join(lines + ([] if not why else ["", why])) + "\n"


def main(environ=os.environ, github=None, pause=time.sleep) -> int:
    def out(text):
        print(text, end="")
        summary = environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with open(summary, "a", encoding="utf-8") as handle:
                handle.write(text)

    try:
        changes = parse_plan(environ.get("PLAN", ""), environ.get("PLAN_SHA256", ""), environ.get("CAP", ""))
        if github is None:
            if not REPOSITORY.fullmatch(environ.get("REPOSITORY", "")) or not environ.get("GH_TOKEN"):
                raise Refused("REPOSITORY or GH_TOKEN is not set")
            github = GitHub(environ["GH_TOKEN"], environ["REPOSITORY"], environ.get("GITHUB_API_URL") or
                            "https://api.github.com")
    except Refused as error:
        out(report({}, f"The plan was refused, and nothing was written: {error}."))
        return 1
    counts = {label: {"applied": 0, "skipped": 0, "refused": 0} for label in sorted({c[2] for c in changes})}
    try:
        counts = apply(changes, github, pause)
    except Stopped as error:
        out(report(counts, f"The run stopped part way: {error}. What was written before stays; run the plan again."))
        return 2
    refused = sum(c["refused"] for c in counts.values())
    out(report(counts, f"{refused} line(s) refused: a label the repository lacks, or a number that is no pull "
                       "request." if refused else ""))
    return 3 if refused else 0


if __name__ == "__main__":
    sys.exit(main())
