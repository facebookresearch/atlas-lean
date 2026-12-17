#!/usr/bin/env python3
"""The merge areas: which merge task may land a path (docs/infra/merging.md#merge-tasks).

    python3 -I scripts/landing/merge_areas.py [--file FILE] AREA... -- [PATH...]

.github/merge-areas.json names the areas and their entries. A path lies in the area of the longest entry that matches
it: an entry ending in `/` matches every path under that folder, any other entry that one path; a path that no entry
matches lies in `other`. A merge task holds the areas its head branch names, `merge/<area>[+<area>...]/<suffix>`
(task_areas). The command prints each PATH outside the AREAs, with its area after a tab, and exits 1 when there is
one, 0 when there is none, and 2 when the file or the arguments are wrong or there is no path. With no PATH after
`--`, it reads them from its input, one a line (`gh pr diff N --name-only | ...`). FILE defaults to this checkout's
.github/merge-areas.json: run it from a clean checkout of main, or give main's copy, never a branch's. Standard
library only; preflight.py and work_in_progress.py load this file from their own checkout.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

SCHEMA = "atlas-merge-areas/v1"
FILE = ".github/merge-areas.json"
OTHER = "other"
AREA = re.compile(r"[a-z][a-z0-9-]*")
BRANCH = re.compile(r"merge/([a-z][a-z0-9-]*(?:\+[a-z][a-z0-9-]*)*)/.+")


def load(text: str) -> dict[str, str]:
    """Each entry of a merge-areas file, with its area; ValueError unless the file is of SCHEMA, with no key given
    twice, every area (`other` aside) named as AREA and given a list of entries, and every entry a string listed once
    that some path can match, as area_of compares them: relative, with no empty, `.` or `..` part and no wildcard."""
    def unique(pairs: list) -> dict:
        if len({key for key, _ in pairs}) != len(pairs):
            raise ValueError("a key is given twice")
        return dict(pairs)
    data = json.loads(text, object_pairs_hook=unique)
    if not isinstance(data, dict) or data.get("schema") != SCHEMA or not isinstance(data.get("areas"), dict):
        raise ValueError(f"not a list of merge areas ({SCHEMA})")
    entries: dict[str, str] = {}
    for area, listed in data["areas"].items():
        if area == OTHER or not AREA.fullmatch(area) or not isinstance(listed, list):
            raise ValueError(f"{area!r} is not an area with a list of entries")
        for entry in listed:
            if not isinstance(entry, str) or not entry or entry in entries:
                raise ValueError(f"{entry!r} is not an entry, or is listed twice")
            parts = (entry[:-1] if entry.endswith("/") else entry).split("/")
            if set("*?[]") & set(entry) or {"", ".", ".."} & set(parts):
                raise ValueError(f"{entry!r} matches no path: an entry is a relative path or folder, with no wildcard")
            entries[entry] = area
    return entries


def area_of(path: str, entries: dict[str, str]) -> str:
    """The area *path* lies in: that of the longest entry matching it, else `other`."""
    if path in entries:
        return entries[path]
    parts = path.split("/")
    for end in range(len(parts) - 1, 0, -1):
        folder = "/".join(parts[:end]) + "/"
        if folder in entries:
            return entries[folder]
    return OTHER


def task_areas(branch: object, entries: dict[str, str]) -> list[str] | None:
    """The areas a merge task's head branch names, `merge/<area>[+<area>...]/<suffix>`, when each is an area of
    *entries* or `other`; None for any other branch."""
    found = BRANCH.fullmatch(branch) if isinstance(branch, str) else None
    areas = list(dict.fromkeys(found.group(1).split("+"))) if found else []
    return areas if areas and set(areas) <= set(entries.values()) | {OTHER} else None


def shown(text: str) -> str:
    """*text* with every character that is not printable escaped, so that a path cannot forge a line."""
    return "".join(c if c.isprintable() else c.encode("unicode_escape").decode("ascii") for c in text)


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    path = Path(__file__).resolve().parents[2] / FILE
    if args[:1] == ["--file"] and len(args) > 1:
        path, args = Path(args[1]), args[2:]
    if "--" not in args or not args.index("--"):
        print("usage: merge_areas.py [--file FILE] AREA... -- [PATH...]", file=sys.stderr)
        return 2
    held, paths = args[:args.index("--")], args[args.index("--") + 1:]
    if not paths:  # one a line from the input, as Git names them: only an empty line names no path
        paths = [line for line in sys.stdin.read().split("\n") if line]
    if not paths:
        print("merge_areas: no path to check", file=sys.stderr)
        return 2
    try:
        entries = load(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        print(f"merge_areas: {shown(str(path))}: {shown(str(error))}", file=sys.stderr)
        return 2
    unknown = sorted(set(held) - set(entries.values()) - {OTHER})
    if unknown:
        print(f"merge_areas: no area {shown(', '.join(unknown))} in {shown(str(path))}", file=sys.stderr)
        return 2
    outside = [(shown(name), area_of(name, entries)) for name in paths if area_of(name, entries) not in held]
    for name, area in outside:
        print(f"{name}\t{area}")
    return 1 if outside else 0


if __name__ == "__main__":
    sys.exit(main())
