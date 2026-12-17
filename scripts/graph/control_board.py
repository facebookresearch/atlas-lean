#!/usr/bin/env python3
"""Write the control board: one HTML page that shows the in-progress list to people, with a snapshot of it inside.

    python3 scripts/graph/control_board.py --out board.html [--data DIR_OR_URL] [--no-snapshot]

The page, control_board.html beside this script, shows who reviews what, whose pull requests wait on their author and
why, what is ready to merge or merging, each author's pull requests by stage, and a search over them, from
in-progress.json.gz and tasks.json.gz (docs/infra/work-in-progress.md). --data is a folder holding both files, or the
address they are published under, by default the release `work-data`. The snapshot is the two files as they are,
gzipped and in base64, which the page decompresses itself, so it needs no network; the job list may be missing. Both
are read up to MAX_READ bytes and decompressed up to MAX_JSON, here and in the page alike. With --no-snapshot the
page holds no data and reads the files from the branch `work-data-files` on raw.githubusercontent.com, where
work-data.yml puts them, or from the address under that host's /facebookresearch/atlas-lean/ that `?data=` gives (and
`?tasks=`): the website publishes that page (website.yml). Files dropped on either page replace its data.

The page runs only its own script: its Content-Security-Policy allows that script by its SHA-256, written here, and
no other script, style sheet, font or image from anywhere, and reads raw.githubusercontent.com alone; it shows every
string of the data as text. Standard library only.
"""

from __future__ import annotations

import argparse
import base64
import gzip
import hashlib
import io
import json
import re
import sys
import urllib.error
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

RELEASE = "https://github.com/facebookresearch/atlas-lean/releases/download/work-data/"
TEMPLATE = Path(__file__).with_name("control_board.html")
FILES = {"in_progress": ("in-progress.json.gz", "atlas-in-progress/v1"),
         "tasks": ("tasks.json.gz", "atlas-work-tasks/v1")}
MAX_READ = 32 * 2**20  # bytes of a file as read, gzipped or not, as in the page
MAX_JSON = 256 * 2**20  # bytes of its JSON, once decompressed
SNAPSHOT = '<script type="application/json" id="snapshot">null</script>'
SCRIPT = re.compile(r"<script>(.*?)</script>", re.DOTALL)
HASH = "'sha256-__SCRIPT_SHA256__'"


def read(source: str, name: str) -> bytes | None:
    """The bytes of *name* in the folder or under the address *source*, at most MAX_READ of them; None when it is not
    there."""
    if re.match(r"https?://", source):
        request = urllib.request.Request(source.rstrip("/") + "/" + name, headers={"User-Agent": "atlas-control-board"})
        try:
            with urllib.request.urlopen(request, timeout=120) as answer:
                data = answer.read(MAX_READ + 1)
        except urllib.error.HTTPError as error:
            if error.code == 404:
                return None
            raise
    else:
        path = Path(source) / name
        if not path.is_file():
            return None
        with path.open("rb") as file:
            data = file.read(MAX_READ + 1)
    if len(data) > MAX_READ:
        raise SystemExit(f"error: {name} is over {MAX_READ} bytes")
    return data


def decoded(data: bytes, name: str) -> bytes:
    """The JSON bytes of *data*, decompressed when gzipped, at most MAX_JSON of them (checked while decompressing)."""
    if data[:2] != b"\x1f\x8b":
        plain = data
    else:
        try:
            with gzip.GzipFile(fileobj=io.BytesIO(data)) as file:
                plain = file.read(MAX_JSON + 1)
        except (OSError, EOFError) as error:
            raise SystemExit(f"error: {name} is not gzipped JSON: {error}") from None
    if len(plain) > MAX_JSON:
        raise SystemExit(f"error: {name} is over {MAX_JSON} bytes once decompressed")
    return plain


def snapshot(source: str) -> dict:
    """The two files of *source*, checked to be what they say, gzipped and in base64."""
    found = {"generated": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
    for key, (name, schema) in FILES.items():
        data = read(source, name)
        if data is None:
            if key == "tasks":
                print(f"warning: no {name} in {source}: the page shows no task details", file=sys.stderr)
                continue
            raise SystemExit(f"error: no {name} in {source}")
        packed = data[:2] == b"\x1f\x8b"
        try:
            content = json.loads(decoded(data, name))
        except ValueError as error:
            raise SystemExit(f"error: {name} is not JSON: {error}") from None
        if not isinstance(content, dict) or content.get("schema") != schema:
            raise SystemExit(f"error: {name} is not {schema}")
        found[key] = base64.b64encode(data if packed else gzip.compress(data, mtime=0)).decode("ascii")
    return found


def page(template: str, data: dict | None) -> str:
    """The page: *template* with *data* in its snapshot element, and its script's hash in its policy."""
    if template.count(SNAPSHOT) != 1 or template.count(HASH) != 1 or len(SCRIPT.findall(template)) != 1:
        raise SystemExit(f"error: {TEMPLATE.name} lacks its snapshot element, its policy's hash or its one script")
    script = SCRIPT.search(template).group(1)
    digest = base64.b64encode(hashlib.sha256(script.encode("utf-8")).digest()).decode("ascii")
    html = template.replace(HASH, f"'sha256-{digest}'")
    if data is not None:  # JSON of base64 strings and a time, with no "<" that could end the element early
        payload = json.dumps(data, separators=(",", ":")).replace("<", "\\u003c")
        html = html.replace(SNAPSHOT, SNAPSHOT.replace(">null<", f">{payload}<"))
    return html


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out", required=True, metavar="FILE", help="where to write the page")
    parser.add_argument("--data", default=RELEASE, metavar="DIR_OR_URL",
                        help="the folder or address of in-progress.json.gz and tasks.json.gz (default the release)")
    parser.add_argument("--no-snapshot", action="store_true", help="write the page with no data in it")
    args = parser.parse_args(argv)
    data = None if args.no_snapshot else snapshot(args.data)
    Path(args.out).write_bytes(page(TEMPLATE.read_text(encoding="utf-8"), data).encode("utf-8"))
    print(f"wrote {args.out}" + ("" if data is None else f" with a snapshot of {args.data}"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
