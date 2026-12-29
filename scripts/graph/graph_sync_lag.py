#!/usr/bin/env python3
"""Count the planned pages a `Graph:` line names that still have no Lean link: how far the graph lags behind its
nominations since the last graph sync (docs/graph/maintaining.md, Graph-sync batches).

    python3 scripts/graph/graph_sync_lag.py [--rev REV] [--ids]

It reads git's objects alone, so a sparse checkout does, and writes nothing. It prints one line:

    graph sync lag: N planned pages named by a Graph: line since <commit> (<date>, <how>) have no Lean link

A page counts when a commit of REV's history (HEAD by default) after that point names its article id on a line that
starts `Graph:`, its row (graph/links/<xx>/<id>.json at REV) has no `object`, the row is no `not_ready` one, and its
subject is a page rather than a folder's README. The point is the newer of the commit
scripts/graph-batch-resolved.txt records as `synced` and the commit the newest `Graph-sync-through:` trailer names.
Only commit messages count: a merged pull request's description, where its `Graph:` lines usually are, is not in git,
so pages named only there are not counted. --ids prints the counted ids after the line, one a line. Exit 0, or 2 for a
usage error or a REV git cannot read.
"""

import argparse
import json
import re
import subprocess
import sys

RESOLVED_PATH = "scripts/graph-batch-resolved.txt"
THROUGH = "Graph-sync-through:"
ARTICLE = re.compile(r"\baf_[0-9a-f]{24}\b")


def git(*args: str, data: str | None = None) -> str:
    return subprocess.run(["git", *args], input=data, check=True, capture_output=True, encoding="utf-8",
                          errors="replace").stdout


def is_ancestor(older: str, newer: str) -> bool:
    return subprocess.run(["git", "merge-base", "--is-ancestor", older, newer], capture_output=True).returncode == 0


def sync_point(rev: str) -> tuple[str, str] | None:
    """The newest state the graph was synced through on *rev*, and how it is known: the commit a `synced` line of
    RESOLVED_PATH records, or the one the newest `Graph-sync-through:` trailer names, whichever descends from the
    other; the synced line when neither does. None for neither."""
    points = []
    resolved = subprocess.run(["git", "show", f"{rev}:{RESOLVED_PATH}"], capture_output=True, encoding="utf-8",
                              errors="replace")
    for line in resolved.stdout.splitlines() if resolved.returncode == 0 else []:
        if (fields := line.split(" ", 2))[0] == "synced" and len(fields) > 1 and re.fullmatch(r"[0-9a-f]{40}", fields[1]):
            points.append((fields[1], "synced line"))
    for line in git("log", "-n", "1", f"--grep=^{THROUGH} ", "--format=%B", rev).splitlines():
        if line.startswith(f"{THROUGH} ") and re.fullmatch(r"[0-9a-f]{40}", value := line[len(THROUGH):].strip()):
            points.append((value, "last batch"))
    points = [point for point in points if is_ancestor(point[0], rev)]
    if not points:
        return None
    best = points[0]
    for point in points[1:]:
        if is_ancestor(best[0], point[0]) and point[0] != best[0]:
            best = point
    return best


def named(base: str, rev: str) -> set[str]:
    """The article ids that `Graph:` lines of the messages of the commits after *base*, up to *rev*, name."""
    found = set()
    for line in git("log", "--format=%B", rev, "--not", base).splitlines():
        if line.startswith("Graph:"):
            found.update(ARTICLE.findall(line))
    return found


def rows(rev: str, ids: set[str]) -> dict[str, dict]:
    """The rows of *ids* at *rev*, by id, read with one `git cat-file --batch`; ids with no row are left out."""
    order = sorted(ids)
    out = subprocess.run(["git", "cat-file", "--batch"], input="".join(f"{rev}:graph/links/{i[3:5]}/{i}.json\n"
                                                                       for i in order).encode(),
                         check=True, capture_output=True).stdout
    found, at = {}, 0
    for article in order:
        header_end = out.index(b"\n", at)
        header = out[at:header_end].split()
        at = header_end + 1
        if len(header) == 2 and header[1] == b"missing":
            continue
        size = int(header[2])
        try:
            found[article] = json.loads(out[at:at + size])
        except ValueError:
            pass
        at += size + 1
    return found


def lagging(row: dict) -> bool:
    """Whether *row* stands for a planned page with no Lean link that a graph task does not hold back."""
    subjects = row.get("subject") or []
    uri = subjects[0].get("uri", "") if subjects and isinstance(subjects[0], dict) else ""
    extensions = row.get("extensions") if isinstance(row.get("extensions"), dict) else {}
    autoform = extensions.get("org.autoform") if isinstance(extensions.get("org.autoform"), dict) else {}
    return (not row.get("object") and not autoform.get("not_ready") and uri.endswith(".md")
            and not uri.endswith("/README.md"))


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n", 1)[0])
    parser.add_argument("--rev", default="HEAD", help="the state of main to count on (default HEAD)")
    parser.add_argument("--ids", action="store_true", help="print the counted article ids after the line")
    args = parser.parse_args(argv)
    try:
        rev = git("rev-parse", "--verify", f"{args.rev}^{{commit}}").strip()
    except subprocess.CalledProcessError:
        print(f"graph_sync_lag.py: {args.rev} is no commit git can read", file=sys.stderr)
        return 2
    point = sync_point(rev)
    if point is None:
        print("graph sync lag: no sync point (no synced line and no Graph-sync-through: trailer on this history)")
        return 0
    base, how = point
    date = git("log", "-n", "1", "--format=%cs", base).strip()
    counted = sorted(article for article, row in rows(rev, named(base, rev)).items() if lagging(row))
    print(f"graph sync lag: {len(counted)} planned pages named by a Graph: line since {base[:12]} ({date}, {how}) "
          "have no Lean link")
    if args.ids:
        print("\n".join(counted))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
