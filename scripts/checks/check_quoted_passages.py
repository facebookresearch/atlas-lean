#!/usr/bin/env python3
r"""Report the quoted passages a change adds to the graph's pages and to Lean doc comments.

    scripts/checks/check_quoted_passages.py                 the lines HEAD adds over its first parent
    scripts/checks/check_quoted_passages.py --base <ref>    the lines added since the merge base of <ref> and HEAD
    scripts/checks/check_quoted_passages.py --enforce       either of the above, failing (exit 1) when it reports one

`scripts/check.sh preflight` runs it in report mode, which never fails on what it finds. CI checks out a pull
request's merge commit with both of its parents, so the first parent is the base the pull request merges into.
Merge groups and pushes check out one commit without its parent: with no base given, it says that it has no
base and checks nothing. Two variables do what the options do, for a caller that runs it through
`scripts/check.sh`, such as a check of a cut's tip against main: ATLAS_QUOTE_BASE=<commit> gives the base when
--base does not, and ATLAS_QUOTE_CHECK=enforce fails as --enforce does (ATLAS_QUOTE_CHECK=report, the default,
reports only; any other value is an error). It prints the base it compared with and where that came from.

It reads, with Git, the lines a change adds or modifies in the graph's pages (graph/roadmap/**/*.md) and in the
doc comments (`/-- ... -/` and `/-! ... -/`) of the Lean files outside autoform/. A quoted passage is a
double-quoted span, straight ("...") or curly (\u201c...\u201d), with at least 20 bytes and four words between its
quotes. It is reported when it touches an added or modified line and no base version of a file the change
touches already quotes it, so a moved page or a re-wrapped paragraph reports nothing. Each report gives the
file, the line of the opening quote and the span's length, never its text.

Not reported:

- a span whose paragraph names a permissive licence and attributes the work: public domain, CC BY or CC BY-SA
  (never a NonCommercial or NoDerivatives variant: CC BY-NC, CC BY-ND, CC BY-NC-SA, CC BY-NC-ND, or a paragraph that
  names NonCommercial or NoDerivatives), CC0, or the Apache, MIT or BSD licences named as licences ("Apache-2.0",
  "MIT License", "BSD-3-Clause" and the like), in a paragraph that also gives a link, a URL, a DOI, an arXiv
  identifier, an ISBN or a copyright mark;
- the first quoted span of a citation, where a quoted title belongs: of a paragraph or list item in a
  `## Sources` or `## References` section (or its singular), of a paragraph that starts with "Source:",
  "Sources:", "Reference:", "References:" or "See also", and of a list item that gives a DOI, an arXiv
  identifier or an ISBN (a second quoted span there is reported);
- a span inside code (a code span or a fenced block) or mathematics ($...$, $$...$$, \(...\), \[...\]).

It imports only the standard library.
"""

from __future__ import annotations

import argparse
import bisect
import os
import re
import subprocess
import sys
from dataclasses import dataclass

MIN_BYTES = 20
MIN_WORDS = 4
BASE_VARIABLE = "ATLAS_QUOTE_BASE"
MODE_VARIABLE = "ATLAS_QUOTE_CHECK"

PAGES = ":(glob)graph/roadmap/**/*.md"
LEAN = ":(glob)**/*.lean"
# AutoformBot's Lean files are the engine's data, not the library (scripts/check_copyright.py).
NOT_ATLAS = ":(exclude)autoform/"
REGULAR = ("100644", "100755")

FENCE = re.compile(r"^\s*(`{3,}|~{3,})")
HEADING = re.compile(r"^ {0,3}(#{1,6})(?:[ \t]+(.*?))?[ \t]*$")
LIST_ITEM = re.compile(r"^\s*(?:[-*+]|\d{1,9}[.)])\s+")
LEAD = re.compile(r"^\s*(?:(?:[-*+]|\d{1,9}[.)])\s+)?[*_]*(?:(?:sources?|references?)[*_]*\s*:|see also\b)", re.I)
CITING_SECTION = re.compile(r"sources?|references?")
CITATION_ID = re.compile(r"\b10\.\d{4,9}/\S|doi\.org/|\barXiv:\s*\d{4}\.\d{4,5}|arxiv\.org/(?:abs|pdf)/|\bISBN\b", re.I)
LICENCE = re.compile(
    r"(?i:\bpublic[ -]domain\b)"
    r"|\bCC[ -]?BY\b(?![ -]?(?i:N[CD])\b)|\bCC0\b"
    r"|\b(?:Apache|MIT|BSD)(?=[ -]?(?:\d+(?:\.\d+)*[ -]?)?(?:[Ll]icen[cs]e|[Cc]lause)|-\d)"
)
# The Creative Commons licences that allow no verbatim reuse here: a paragraph that names one exempts nothing.
NOT_PERMISSIVE = re.compile(r"(?i)\bnon[ -]?commercial\b|\bno[ -]?derivatives?\b|\bno[ -]?derivs\b")
ATTRIBUTION = re.compile(r"https?://|\]\(|\u00a9|\([cC]\)|\b[Cc]opyright\b")
# Code spans first, so that a dollar sign in code opens no mathematics.
MASKS = (
    re.compile(r"(?<!`)(`+)(?!`).+?(?<!`)\1(?!`)", re.S),
    re.compile(r"\$\$.+?\$\$", re.S),
    re.compile(r"\\\[.+?\\\]", re.S),
    re.compile(r"\\\(.+?\\\)", re.S),
    re.compile(r"(?<![\\$])\$(?!\$)(?:\\.|[^$\\])+\$"),
)
CHAR_LITERAL = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
IDENT_END = re.compile(r"[\w'!?\u2080-\u209c]")
HUNK = re.compile(rb"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", re.M)


class GitError(Exception):
    pass


def git(*args: str, data: bytes | None = None) -> bytes:
    run = subprocess.run(["git", *args], input=data, capture_output=True, check=False)
    if run.returncode:
        raise GitError(f"git {args[0]} failed: {run.stderr.decode(errors='replace').strip()[:200]}")
    return run.stdout


def commit(rev: str) -> str | None:
    run = subprocess.run(["git", "rev-parse", "--verify", "--quiet", "--end-of-options", rev + "^{commit}"],
                         capture_output=True, text=True, check=False)
    sha = run.stdout.strip()
    return sha if run.returncode == 0 and sha else None


@dataclass
class Paragraph:
    lines: list[tuple[int, str]]
    section: str


@dataclass(frozen=True)
class Span:
    line: int
    lines: frozenset[int]
    text: str
    size: int
    words: int
    allowed: bool


def paragraphs(lines: list[tuple[int, str]]) -> list[Paragraph]:
    """Runs of text lines, split at blank lines, headings and list items, outside fences and display maths.

    A level-two heading names the section of the paragraphs after it, up to the next heading of level one or two.
    """
    out: list[Paragraph] = []
    current: list[tuple[int, str]] = []
    section = ""
    fence = ""
    math_end = ""
    for number, text in lines:
        stripped = text.strip()
        if fence:
            if len(stripped) >= len(fence) and stripped == fence[0] * len(stripped):
                fence = ""
            continue
        if math_end:
            if math_end in stripped:
                math_end = ""
            continue
        opening = FENCE.match(text)
        heading = HEADING.match(text)
        starts_math = (stripped.startswith("$$") and stripped.count("$$") == 1) or (
            stripped.startswith("\\[") and "\\]" not in stripped)
        if current and (opening or heading or starts_math or not stripped or LIST_ITEM.match(text)):
            out.append(Paragraph(current, section))
            current = []
        if opening:
            fence = opening.group(1)
        elif starts_math:
            math_end = "$$" if stripped.startswith("$$") else "\\]"
        elif heading:
            if len(heading.group(1)) == 1:
                section = ""
            elif len(heading.group(1)) == 2:
                section = (heading.group(2) or "").strip("# \t").lower()
        elif stripped:
            current.append((number, text))
    if current:
        out.append(Paragraph(current, section))
    return out


def mask(text: str) -> str:
    for pattern in MASKS:
        text = pattern.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), text)
    return text


def quote_pairs(masked: str) -> list[tuple[int, int]]:
    straight = [i for i, ch in enumerate(masked) if ch == '"']
    pairs = list(zip(straight[0::2], straight[1::2]))
    opener = None
    for i, ch in enumerate(masked):
        if ch == "\u201c":
            opener = i
        elif ch == "\u201d" and opener is not None:
            pairs.append((opener, i))
            opener = None
    return sorted(pairs)


def spans(paragraph: Paragraph) -> list[Span]:
    numbers = [number for number, _ in paragraph.lines]
    texts = [text for _, text in paragraph.lines]
    joined = "\n".join(texts)
    masked = mask(joined)
    starts = [0]
    for text in texts[:-1]:
        starts.append(starts[-1] + len(text) + 1)
    citing = bool(CITING_SECTION.fullmatch(paragraph.section) or LEAD.match(texts[0])
                  or (LIST_ITEM.match(texts[0]) and CITATION_ID.search(joined)))
    licensed = bool(LICENCE.search(joined) and not NOT_PERMISSIVE.search(joined)
                    and (ATTRIBUTION.search(joined) or CITATION_ID.search(joined)))
    out = []
    for k, (a, b) in enumerate(quote_pairs(masked)):
        inner = " ".join(joined[a + 1:b].split())
        words = sum(1 for word in masked[a + 1:b].split() if any(ch.isalnum() for ch in word))
        first = bisect.bisect_right(starts, a) - 1
        last = bisect.bisect_right(starts, b) - 1
        out.append(Span(numbers[first], frozenset(numbers[first:last + 1]), inner, len(inner.encode("utf-8")),
                        words, licensed or (citing and k == 0)))
    return out


def doc_comments(text: str) -> list[list[tuple[int, str]]]:
    """The doc comments of a Lean file, `/-- ... -/` and `/-! ... -/`, each as its lines (number, text)."""
    found = []
    i, n, line = 0, len(text), 1
    while i < n:
        ch = text[i]
        if ch == "\n":
            line += 1
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = n if end < 0 else end
        elif text.startswith("/-", i):
            is_doc = i + 2 < n and text[i + 2] in "-!"
            body = i + 3 if is_doc else i + 2
            depth, j = 1, body
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if is_doc:
                content = text[body:j - 2 if depth == 0 else n]
                found.append([(line + k, part.rstrip("\r")) for k, part in enumerate(content.split("\n"))])
            line += text.count("\n", i, j)
            i = j
        elif ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            line += text.count("\n", i, min(j + 1, n))
            i = j + 1
        elif ch == "'" and not (i and IDENT_END.match(text[i - 1])):
            literal = CHAR_LITERAL.match(text, i)
            i = literal.end() if literal else i + 1
        else:
            i += 1
    return found


def file_spans(path: str, data: bytes) -> list[Span]:
    text = data.decode("utf-8", errors="replace")
    if path.endswith(".lean"):
        blocks = doc_comments(text)
    else:
        blocks = [[(k + 1, part.rstrip("\r")) for k, part in enumerate(text.split("\n"))]]
    return [span for block in blocks for paragraph in paragraphs(block) for span in spans(paragraph)]


def read_blobs(shas: list[str]) -> dict[str, bytes]:
    unique = sorted(set(shas))
    if not unique:
        return {}
    out = git("cat-file", "--batch", data=("\n".join(unique) + "\n").encode("ascii"))
    blobs, pos = {}, 0
    for sha in unique:
        end = out.index(b"\n", pos)
        header = out[pos:end].split()
        if len(header) != 3 or header[0].decode() != sha or header[1] != b"blob":
            raise GitError(f"cannot read blob {sha[:12]}")
        size = int(header[2])
        blobs[sha] = out[end + 1:end + 1 + size]
        pos = end + 2 + size
    return blobs


def added_lines(old: str, new: str) -> set[int]:
    out = git("diff", "--no-color", "--no-ext-diff", "--no-textconv", "-U0", old, new)
    lines: set[int] = set()
    for hunk in HUNK.finditer(out):
        start = int(hunk.group(1))
        lines.update(range(start, start + (int(hunk.group(2)) if hunk.group(2) is not None else 1)))
    return lines


@dataclass(frozen=True)
class Finding:
    path: str
    line: int
    size: int
    words: int


def check(base: str) -> tuple[list[Finding], int]:
    """The new quoted passages of HEAD over <base>, and the number of changed files read."""
    raw = git("diff", "--raw", "-z", "--no-abbrev", "--no-renames", "--no-color", "--diff-filter=ADM",
              base, "HEAD", "--", PAGES, LEAN, NOT_ATLAS)
    fields = raw.split(b"\0")
    entries = []
    for meta, path in zip(fields[0::2], fields[1::2]):
        old_mode, new_mode, old, new, status = meta.decode("ascii").lstrip(":").split(" ")
        entries.append((status, path.decode("utf-8", errors="replace"), old_mode, new_mode, old, new))
    olds = [(p, o) for s, p, om, _, o, _ in entries if s in "DM" and om in REGULAR]
    news = [(s, p, o, n) for s, p, _, nm, o, n in entries if s in "AM" and nm in REGULAR]
    blobs = read_blobs([o for _, o in olds] + [n for _, _, _, n in news])
    existing = {span.text for path, old in olds for span in file_spans(path, blobs[old])}
    findings = []
    for status, path, old, new in news:
        data = blobs[new]
        if status == "A":
            changed = set(range(1, data.count(b"\n") + 2))
        else:
            changed = added_lines(old, new)
        for span in file_spans(path, data):
            if (span.size >= MIN_BYTES and span.words >= MIN_WORDS and not span.allowed
                    and span.lines & changed and span.text not in existing):
                findings.append(Finding(path, span.line, span.size, span.words))
    return findings, len(news)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", help=f"compare HEAD with the merge base of this ref and HEAD (default: ${BASE_VARIABLE},"
                                   " else HEAD's first parent)")
    ap.add_argument("--enforce", action="store_true",
                    help=f"fail (exit 1) when a new quoted passage is found (as {MODE_VARIABLE}=enforce)")
    a = ap.parse_args(argv)
    mode = os.environ.get(MODE_VARIABLE, "report")
    if mode not in ("report", "enforce"):
        print(f"FAIL [quotes]: {MODE_VARIABLE} must be report or enforce, not {mode!r}", file=sys.stderr)
        return 2
    enforce = a.enforce or mode == "enforce"
    head = commit("HEAD")
    if head is None:
        print("FAIL [quotes]: HEAD is not a commit", file=sys.stderr)
        return 2
    given, origin = (a.base, "--base") if a.base else (os.environ.get(BASE_VARIABLE, ""), BASE_VARIABLE)
    if given:
        ref = commit(given)
        if ref is None:
            print(f"FAIL [quotes]: {origin} {given} is not a commit here", file=sys.stderr)
            return 2
        try:
            base = git("merge-base", ref, head).decode("ascii").strip()
        except GitError as e:
            print(f"FAIL [quotes]: no merge base of {ref[:12]} ({origin}) and HEAD: {e}", file=sys.stderr)
            return 2
        origin = f"the merge base of {origin} {ref[:12]} and HEAD"
    else:
        base = commit("HEAD^1")
        if base is None:
            print("ok [quotes]: no base: HEAD's first parent is not in this checkout and no base was given;"
                  " nothing compared, so nothing checked.")
            return 0
        origin = "HEAD's first parent"
    try:
        findings, read = check(base)
    except GitError as e:
        print(f"{'FAIL' if enforce else 'NOTE'} [quotes]: could not compare HEAD with {base[:12]} ({origin}): {e}",
              file=sys.stderr)
        return 2 if enforce else 0
    tag = "FAIL" if enforce else "REPORT"
    for f in sorted(findings, key=lambda f: (f.path, f.line)):
        print(f"{tag} [quotes]: {f.path}:{f.line}: a new quoted passage of {f.size} bytes, {f.words} words")
    files = len({f.path for f in findings})
    since = f"since {base[:12]}, {origin}"
    if findings and enforce:
        print(f"FAIL [quotes]: {len(findings)} new quoted passage(s) in {files} of {read} changed file(s) {since}.",
              file=sys.stderr)
        return 1
    if findings:
        print(f"ok [quotes]: {len(findings)} new quoted passage(s) reported in {files} of {read} changed file(s)"
              f" {since} (report mode: not failing).")
    else:
        print(f"ok [quotes]: no new quoted passage in {read} changed file(s) {since}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
