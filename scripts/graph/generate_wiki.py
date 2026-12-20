#!/usr/bin/env python3
"""Lay out ATLAS wiki pages from the Lean sources: the library scripts/graph/sync_wiki.py imports.

ATLAS v2 is the root Lake package: every public MathlibExt, CSLibExt,
PhyslibExt, Domains and WantedExt declaration with a docstring becomes one article whose
statement is that docstring. Theorems are proved and definitions defined unless their
module contains `sorry`; `theorem_wanted` entries are stated results waiting
for a proof, and `def_wanted` entries stay unstated, because Autoform counts a
stated definition as defined.

scripts/taxonomy.json is the wiki's editorial structure: its regions, the
subjects inside them, each subject's fields and subfields, and where each Lean
module or directory sits among them, under what title. Lean paths do not decide
where an article appears.

The wiki's pages are committed: sync_wiki.py seeded them once from generate()
and adds pages for new declarations, and nothing here writes a file.
"""

from __future__ import annotations

import bisect
import functools
import json
import re
import sys
import textwrap
import unicodedata
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[2]
# AutoformBot's engine is the checkout's own autoform/: the scripts import autoform_cli from there, ahead of any copy
# installed in the environment, which supplies only its dependencies. A checkout without autoform/ (CI's sparse ones
# leave it out) uses the installed copy. The folder goes right after sys.path's first entry, the running script's
# folder or the working directory, so that autoform/'s own tests/ and scripts/ never come before the checkout's.
# Every script of scripts/ that uses the engine runs this first: generate_wiki and extract_v2_lean_dependencies
# hold it, and the others import one of them.
ENGINE = ROOT / "autoform"
if (ENGINE / "autoform_cli").is_dir() and str(ENGINE) not in sys.path:
    sys.path.insert(1 if sys.path else 0, str(ENGINE))

from autoform_cli.lean import index_project  # noqa: E402
from autoform_cli.markdown import article_parts, link_targets, outside_fences  # noqa: E402
from autoform_cli.status import DEFINITION_DECLARATIONS  # noqa: E402

if __package__:
    from . import graph_folder
else:
    import graph_folder

# The wiki's folder, graph/ or blueprint/, whichever this checkout has (graph_folder).
VAULT = ROOT / graph_folder.at_import(ROOT)
ROADMAP = VAULT / "roadmap"
SOURCES = VAULT / "sources"
PAGE_MAP = VAULT / "pages.json"
MAX_CHILDREN = 20  # `autoform audit` reports containers above 24.
# A `navigation: module` page may hold as many articles as the explorer maps.
MAX_MODULE_CHILDREN = 120
# Headings with a meaning on Autoform pages; a module section never takes one.
RESERVED_HEADINGS = {"contents", "depends on", "mathematical overview", "proof depends on", "sources"}
# The words around internal ids in a citation that names no work: "concept `jis_sem_…`; source statements `jis_…`".
ID_WORDS = {"and", "block", "clause", "concept", "from", "frozen", "lines", "required", "source", "sources", "statement", "statements"}

TAXONOMY = ROOT / "scripts" / "taxonomy.json"
TAXONOMY_SCHEMA = "atlas-wiki-taxonomy/v1"
# Where a module the taxonomy does not place yet appears, so it is visible until someone places it.
UNPLACED = {
    "slug": "not-yet-classified",
    "title": "Unsorted yet",
    "description": "Topics added since this subject's fields were last revised, listed here until an editor places them.",
    "subfields": [],
}

# Library -> top-level directory -> subject when the names differ. The taxonomy places
# almost every module; these subjects hold only the modules it does not place yet.
LIBRARIES = {
    "MathlibExt": {
        "AlgebraicTopology": "Topology",
        "Algorithms": "ComputerScience",
        "Complexity": "TheoryOfComputation",
        "Computability": "TheoryOfComputation",
        "ControlTheory": "Analysis",
        "Data": "ComputerScience",
        "Interpolation": "Analysis",
        "Languages": "ComputerScience",
        "ModelTheory": "Logic",
        "Quantum": "QuantumInformation",
    },
    "CSLibExt": {
        "Algorithms": "ComputerScience",
        "AutomatedReasoning": "Logic",
        "Bioinformatics": "Biology",
        "Coding": "InformationTheory",
        "Complexity": "TheoryOfComputation",
        "Computability": "TheoryOfComputation",
        "Crypto": "ComputerScience",
        "Databases": "ComputerScience",
        "Foundations": "ComputerScience",
        "InformationRetrieval": "ComputerScience",
        "Languages": "ComputerScience",
        "Logics": "Logic",
        "MachineLearning": "ComputerScience",
        "Parallel": "ComputerScience",
        "Planning": "ComputerScience",
        "Privacy": "ComputerScience",
        "Security": "ComputerScience",
        "Specs": "ComputerScience",
        "Tactic": "ComputerScience",
        "Testing": "ComputerScience",
    },
    "PhyslibExt": {
        "Basic": "Physics",
        "Biomechanics": "Physics",
        "BiomedicalImaging": "Physics",
        "Biophysics": "Physics",
        "Circuits": "Physics",
        "ClassicalMechanics": "Physics",
        "CondensedMatter": "StatisticalMechanics",
        "Elasticity": "Physics",
        "Electromagnetism": "Physics",
        "Electronics": "Physics",
        "Engineering": "Physics",
        "FluidDynamics": "Physics",
        "HeatTransfer": "Physics",
        "Instrumentation": "Physics",
        "Mechanics": "Physics",
        "Numerical": "Physics",
        "Quantum": "Physics",
        "QuantumMechanics": "Physics",
        "Reliability": "Physics",
        "SpaceAndTime": "Physics",
        "SpaceSystems": "Physics",
        "StatisticalMechanics": "StatisticalMechanics",
        "Statistics": "Physics",
        "Units": "Physics",
    },
    "Domains": {"MaterialsScience": "Physics", "OperationsResearch": "Economics",
                "Transport": "Economics", "Urban": "Economics"},
    "WantedExt": {"Complexity": "TheoryOfComputation", "Computation": "TheoryOfComputation", "ModelTheory": "Logic"},
}
# The libraries' sources live under library/, each in the folder lakefile.toml gives as its srcDir: the libraries
# above in library/<library>/, their test libraries in library/tests/<library>/. Module names are the same as before
# that layout, so a module's file is its library's folder followed by the rest of its name, and a path of the earlier
# layout, <library>/..., names the same module.
SOURCE_FOLDER = "library"


def source_folder(library: str) -> str:
    """The folder of *library*'s modules, relative to the repository root (lakefile.toml's srcDir, as
    scripts/check_lake_surface.py requires it)."""
    return f"{SOURCE_FOLDER}/tests/{library}" if library.endswith("Test") else f"{SOURCE_FOLDER}/{library}"


def module_file(module: str | tuple[str, ...]) -> Path:
    """The file of *module*, given as a path without `.lean` (as scripts/taxonomy.json keys it) or as its name's
    components, relative to the repository root."""
    parts = tuple(module.split("/")) if isinstance(module, str) else tuple(module)
    return Path(source_folder(parts[0]), *parts[1:]).with_suffix(".lean")


def library_folder(library: str) -> Path:
    """The folder of *library*'s modules in the tree at ROOT: source_folder's, or, in a tree from before that layout
    (an older commit, which a graph batch or a scoped sync reads as ROOT), the library's own name at the top."""
    folder = ROOT / source_folder(library)
    return ROOT / library if not folder.is_dir() and (ROOT / library).is_dir() else folder


def module_source(module: str | tuple[str, ...]) -> Path:
    """The file of *module* (as module_file takes it) in the tree at ROOT, in its library's folder there
    (library_folder)."""
    parts = tuple(module.split("/")) if isinstance(module, str) else tuple(module)
    return library_folder(parts[0]).joinpath(*parts[1:]).with_suffix(".lean")


def module_parts(path: str | Path) -> tuple[str, ...]:
    """The components of the module the Lean file *path*, relative to the repository root, holds: the path without
    `.lean` and without its library's folder above the library (see source_folder)."""
    parts = Path(path).with_suffix("").parts
    if parts[:2] == (SOURCE_FOLDER, "tests") and len(parts) > 2:
        return parts[2:]
    return parts[1:] if parts[:1] == (SOURCE_FOLDER,) and len(parts) > 1 else parts
# Declarations inside a `mutual` block are indented; `declaration_lines` takes indented matches only there, or
# where the Lean index puts a declaration.
V2_DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?P<mods>(?:(?:private|protected|noncomputable|partial|unsafe|public|nonrec|scoped)\s+)*)"
    r"(?P<kw>theorem_wanted|def_wanted|theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)\b"
    r"\s*(?P<name>[^\s:(\[{]*)"
)
WANTED = {"theorem_wanted": "theorem", "def_wanted": "def"}
# A bold run, as the site reads one: it may hold a lone asterisk, as in "A\* search" or "$c_0^*$", and wrap over the
# lines of its paragraph; it ends at the first "**", and a blank line leaves it unclosed. A bold name is one.
BOLD_RUN = r"(?:[^*\n]|\*(?!\*)|\n(?![ \t]*(?:\n|\Z)))+"
BOLD_TITLE = re.compile(rf"^\*\*(?P<title>{BOLD_RUN})\*\*")
ARTICLE_ID = re.compile(r"^article_id: (af_[0-9a-f]{24})$", re.M)
COMMENT_DELIMITER = re.compile(r"/-|-/")
LINK_SYNTAX = re.compile(r"\[([^\]\n]*)\]\(([^)\n]*)\)")
LINK_TARGET = re.compile(r"(?:[a-z][a-z0-9+.-]*:|#)\S*|[^\s()]+\.(?:md|html)(?:#\S*)?")
MATH_SPAN = re.compile(
    r"(?s)(?<!\\)(?P<dollars>\${1,2}).*?(?<!\\)(?P=dollars)|\\\(.*?\\\)|\\\[.*?\\\]"
)
# Arithmatex renders $$...$$ as display math only when it is a paragraph of its own;
# a formula on lines of its own gets one.
DISPLAY_MATH = re.compile(r"\s*^[ \t]*(\$\$(?:\\.|(?!\$\$)[^\\])+?\$\$)[ \t]*$\s*", re.M | re.S)


@dataclass
class Target:
    book: str
    idx: int
    title: str
    slug: str
    location: str
    description: str
    declaration: str
    lean: str | None
    statement: bool
    proof: bool
    names: list[str]
    citations: list[str] = field(default_factory=list)
    module: tuple[str, ...] = ()
    # The `# ` heading of the module docstring, if any.
    module_title: str = ""
    # The doc heading, named section and namespace the declaration sits under.
    sections: tuple[str, str, str] = ("", "", "")
    path: Path = Path()
    # The 1-based line of the declaration in its module, 0 when unknown.
    line: int = 0
    depends: list[Target] = field(default_factory=list)
    proof_depends: list[Target] = field(default_factory=list)
    # The statement as the page shows it, when that leaves out a label the docstring opens with (see load_library);
    # None when it is the description. The description stays the whole statement, so that an edit of the label alone
    # is a docstring edit too (sync_wiki.docstring_digest).
    shown: str | None = None
    # The docstring's `Source claims:` paragraphs, each as the page's Remarks section shows it (see docstring_parts).
    remarks: list[str] = field(default_factory=list)


@dataclass
class Container:
    title: str
    slug: str
    children: list[Container | Target]
    prose: str = ""
    path: Path = Path()
    navigation: str | None = None
    # One section title per child, for a module page whose source has sections.
    groups: list[str] | None = None
    # Whether a placement names its folder (topic_folders): assign_paths numbers a sibling, never it.
    named: bool = False


# MkDocs serves a folder's README.md as its index.md, and a case-insensitive disk
# holds readme.md and README.md as one file, so no page takes either name.
RESERVED_SLUGS = frozenset({"index", "readme"})


def slugify(text: str, limit: int = 48) -> str:
    slug = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return slug[:limit].rstrip("-") or "untitled"


def link_text(text: str) -> str:
    """*text*, a title, as a link's label: each square bracket of its prose escaped (escaped_brackets), so that the
    label shows the title as written and stays one link; its code and math as written."""
    return escaped_brackets(text)


def followed_links(text: str) -> list[re.Match[str]]:
    """The links of *text* (LINK_SYNTAX) whose target is a URL, a fragment or a page (LINK_TARGET), with any title:
    those the site follows, which not_a_link keeps."""
    found = []
    for link in LINK_SYNTAX.finditer(text):
        target = re.fullmatch(r"(\S+)(?:[ \t]+(?:\"[^\"]*\"|'[^']*'))?", link.group(2))
        if target is not None and LINK_TARGET.fullmatch(target.group(1)):
            found.append(link)
    return found


def title_spans(text: str) -> list[tuple[str, str]]:
    """*text*, a title or a link's label, cut into its parts as the site reads a heading, in order: "code" for a code
    span (code_spans), "math" for an inline formula between them ($...$ or \\(...\\), as _FORMULA reads one), whole,
    whatever it holds, a LaTeX environment included, and "prose" for the rest. The site reads no display math there."""
    parts, at = [], 0
    for start, end in [*code_spans(text), (len(text), len(text))]:
        for formula in _FORMULA.finditer(text, at, start):
            parts += [("prose", text[at:formula.start()]), ("math", formula.group())]
            at = formula.end()
        parts += [("prose", text[at:start]), ("code", text[start:end])]
        at = end
    return [(kind, part) for kind, part in parts if part]


def escaped_brackets(text: str, keep_links: bool = False) -> str:
    """*text* with each square bracket of its prose (see title_spans) that no backslash escapes written escaped,
    "\\[" or "\\]", which the site and Obsidian show as the bracket and read as no part of a link, an image, a footnote
    or a wikilink. Code and math stay as written: the site reads them before any link, so a bracket there shows as
    itself and opens or ends nothing, and a backslash would show, or would change the formula. With *keep_links*, a
    link the site follows (followed_links) stays a link."""
    if "[" not in text and "]" not in text:
        return text
    kept = {at for link in followed_links(text) for at in (link.start(), link.end(1))} if keep_links else set()
    out, at = [], 0
    for kind, part in title_spans(text):
        if kind != "prose":
            out.append(part)
        else:
            backslashes = 0
            for offset, character in enumerate(part):
                if character in "[]" and backslashes % 2 == 0 and at + offset not in kept:
                    out.append("\\")
                out.append(character)
                backslashes = backslashes + 1 if character == "\\" else 0
        at += len(part)
    return "".join(out)


# What the square brackets of a title's prose could open: an inline link or image ("]("), a reference link ("]["), an
# image ("!["), a footnote ("[^"), or a wikilink or embed, as Obsidian reads "[[" and "]]".
LINK_OPENERS = re.compile(r"\]\(|\]\[|!\[|\[\^|\[\[|\]\]")


def title_heading(title: str, body: str = "") -> str:
    """*title* as a page's heading: as written, its square brackets included, unless a bracket of its prose could open
    a link, an image, a footnote or a wikilink (LINK_OPENERS) outside the links the site follows (followed_links), or
    the page's *body* defines a link reference, which a bracketed run of the heading could name; then with each
    bracket of its prose escaped (escaped_brackets), those links kept."""
    if "[" not in title and "]" not in title:
        return title
    plain = title
    for link in followed_links(title):
        plain = plain[:link.start()] + " " * (link.end() - link.start()) + plain[link.end():]
    prose = " ".join(part for kind, part in title_spans(plain) if kind == "prose")
    if LINK_OPENERS.search(prose) or any(_REFERENCE_LINE.match(line) for line in body.splitlines()):
        return escaped_brackets(title, keep_links=True)
    return title


def chunk(title: str, slug: str, children: list, ranges: bool = True) -> Container:
    """Nest children under parts so that no container exceeds MAX_CHILDREN.

    A part is named by its first and last child, from one to the other; a list
    in dependency order names its parts by number, since such a name would read
    as a range of titles.
    """
    if len(children) <= MAX_CHILDREN:
        return Container(title, slug, children)
    size = MAX_CHILDREN
    while -(-len(children) // size) > MAX_CHILDREN:
        size *= MAX_CHILDREN
    parts = [children[start : start + size] for start in range(0, len(children), size)]
    nested = []
    for number, part in enumerate(parts, 1):
        if len(part) > 1 and ranges:
            name = f"{part[0].title} to {part[-1].title}"
        else:
            name = f"Part {number} of {len(parts)}"
        page = chunk(name, f"part-{number:02d}", part, ranges)
        page.navigation = "transparent"
        nested.append(page)
    return Container(title, slug, nested)


def safe_math_markdown(text: str, heading: bool = False) -> str:
    """Keep TeX comparisons from opening raw-HTML tags inside site cards, and plain-text math that
    reads as Markdown link syntax, such as [x^{λ+δ}](a_δ f), from becoming a link (kept_markdown).
    Where the site would still refuse the text, which shows the whole page as typed, as plain-text
    math in prose can make it (z•_{rec}x, j<a), the prose is escaped too (escaped_markdown), if
    that is what the site then publishes; anything the site publishes stays as it was written. A
    *heading* is read as the site reads a page's heading."""
    kept = kept_markdown(text)
    if not MAYBE_REFUSED.search(kept):
        return kept
    escaped = escaped_markdown(text)
    # The site is asked only when the escapes would change something.
    if escaped == kept or not site_refuses(kept, heading):
        return kept
    return kept if site_refuses(escaped, heading) else escaped


# What can make the site refuse a text: a brace (an attribute list), a `<` before a letter (an HTML tag), and a
# character reference. A text with none of them is not checked.
MAYBE_REFUSED = re.compile(r"[{}]|<[A-Za-z/!?]|&#?[A-Za-z0-9]+;")


def publishable(text: str, heading: bool = False) -> str:
    """*text*, as an author wrote it (a title, a source), unless the site would refuse it, showing the whole page as
    typed: then escaped (escaped_markdown), if that is what the site publishes."""
    if not MAYBE_REFUSED.search(text):
        return text
    escaped = escaped_markdown(text)
    if escaped == text or not site_refuses(text, heading):
        return text
    return text if site_refuses(escaped, heading) else escaped


def site_refuses(text: str, heading: bool = False) -> bool:
    """Whether the site would refuse a page holding *text*, as its heading or in its body, showing the page as typed
    (Autoform's publishable_article)."""
    from autoform_cli.ui.publishable import publishable_article

    return bool(publishable_article(f"# {text}\n" if heading else f"# Page\n\n{text}\n")[1])


def kept_markdown(text: str) -> str:
    """*text* with each formula's TeX comparisons kept from opening HTML tags, and plain-text math that reads as
    link syntax outside formulas and code kept from being a link (not_a_link)."""
    out, at = [], 0
    for span in MATH_SPAN.finditer(text):
        out += [not_a_link_outside_code(text[at : span.start()]), re.sub(r"<(?=[A-Za-z_\\])", r"\\lt ", span.group())]
        at = span.end()
    return "".join(out) + not_a_link_outside_code(text[at:])


def not_a_link_outside_code(text: str) -> str:
    out, at = [], 0
    for span in code_spans(text):
        out += [not_a_link(text[at : span[0]]), text[span[0] : span[1]]]
        at = span[1]
    return "".join(out) + not_a_link(text[at:])


def escaped_markdown(text: str) -> str:
    """kept_markdown, with the prose outside code, links and formulas (markdown_spans) also kept from reading as
    markup the site refuses or as emphasis (plain_prose)."""
    parts = markdown_spans(text)
    out = []
    for at, (kind, part) in enumerate(parts):
        if kind == "prose":
            # What is next to the part: the text's edge, or another part, which the escapes leave be.
            left = "" if at == 0 else None
            right = "" if at == len(parts) - 1 else None
            out.append(plain_prose(not_a_link(part), left, right))
        elif kind == "math":
            out.append(re.sub(r"<(?=[A-Za-z_\\])", r"\\lt ", part))
        else:
            out.append(part)
    return "".join(out)


def not_a_link(text: str) -> str:
    """Keep [text](target) a link only when the target is a URL, a fragment or a page. A backslash
    can't escape it, as \\[ and \\( open math here, nor can an entity, which the site refuses: a
    space parts the brackets from the parenthesis."""
    def kept(link: re.Match[str]) -> str:
        target = re.fullmatch(r"(\S+)(?:[ \t]+(?:\"[^\"]*\"|'[^']*'))?", link.group(2))
        if target is not None and LINK_TARGET.fullmatch(target.group(1)):
            return link.group()
        return f"[{link.group(1)}] ({link.group(2)})"
    return LINK_SYNTAX.sub(kept, text)


# The lines markdown_spans leaves as they are: a fence's lines, wherever it opens (after any indentation, quote or list
# marker, as pymdownx.superfences opens fences), a line of indented code after a blank line, and a link reference
# definition, whose destination is a URL. More is left as written than the renderer would leave, never less.
# Each repetition takes a marker, so a line of spaces is matched in linear time, not in every way of splitting it.
_FENCE_LINE = re.compile(r"^(?:[ \t]*(?:>|[-+*]|\d{1,9}[.)]))*[ \t]*(`{3,}|~{3,})")
_INDENTED_LINE = re.compile(r"^(?: {4}|\t)")
_REFERENCE_LINE = re.compile(r"^ {0,3}\[[^\]\n]+\]:[ \t]*\S")
# Display math, whole, before any line of it is read as code: $$...$$, \[...\] and a LaTeX environment.
_DISPLAY = re.compile(r"(?<!\\)\$\$|\\\[|\\begin\{([A-Za-z]+\*?)\}")
# Within a line, before the formulas: a code span, an HTML comment and an autolink, read in source order
# (inline_literals), which the site shows as written; after them, in what is left, a bare URL and a link's destination
# when it is one (LINK_TARGET), with any title, which the site follows as written.
_BACKTICK_RUN = re.compile(r"`+")
_ENVIRONMENT_TAG = re.compile(r"\\(begin|end)\{([A-Za-z]+\*?)\}")
_AUTOLINK = re.compile(r"<[A-Za-z][A-Za-z0-9+.-]{1,31}:[^\s<>]*>|<[^\s<>@]+@[^\s<>@]+>")
_ADDRESS = re.compile(
    r"(?<![\w/])(?:https?|ftp)://[^\s<>\"'`]+"
    r"|(?<=\])\((?P<destination>[^()\s]*(?:\([^()\s]*\)[^()\s]*)*)(?:[ \t]+(?:\"[^\"\n]*\"|'[^'\n]*'))?\)")
# The inline formulas as pymdownx.arithmatex reads them, its dollars smart: $...$ with no space inside either dollar,
# and \(...\).
_FORMULA = re.compile(r"(?<!\\)\$(?!\s)(?:\\.|[^\\$])+?(?<!\s)\$|\\\((?:\\[^)]|[^\\])+?\\\)", re.S)
_BLANK_LINE = re.compile(r"\n[ \t\r]*\n")


def markdown_spans(text: str) -> list[tuple[str, str]]:
    """*text* cut into its parts, each with its kind, in order: "literal" for what the site shows or follows as
    written (fenced and indented code, code spans, HTML comments, autolinks, bare URLs, links' destinations and
    link reference definitions), "math" for a formula, display math or a LaTeX environment (environments of its
    name nested in it included), which the math renderer reads, and "prose" for the rest. Fences come first, then
    display math, whole, then the other code, then the inline formulas, as the renderer reads them: no part runs
    across a blank line but display math, nor across a fence."""
    taken: list[tuple[int, int, str]] = []
    lines = text.splitlines(keepends=True)
    starts = [0]
    for line in lines:
        starts.append(starts[-1] + len(line))
    fence = None
    for line, start, end in zip(lines, starts, starts[1:]):
        if fence is not None:
            taken.append((start, end, "literal"))
            shut = _FENCE_LINE.match(line)
            if shut and shut.group(1)[0] == fence[0] and len(shut.group(1)) >= len(fence) \
                    and not line[shut.end():].strip():
                fence = None
        elif opened := _FENCE_LINE.match(line):
            fence = opened.group(1)
            taken.append((start, end, "literal"))

    def free(spans: list[tuple[int, int, str]]):
        at = 0
        for start, end, _ in sorted(spans):
            if at < start:
                yield at, start
            at = max(at, end)
        if at < len(text):
            yield at, len(text)

    display = []
    for start, stop in list(free(taken)):
        at, environments, unclosed = start, None, set()
        while (opened := _DISPLAY.search(text, at, stop)) is not None:
            end = None
            if opened.group(1):
                if environments is None:
                    environments = environment_ends(text, start, stop)
                end = environments.get(opened.start())
            elif opened.group() not in unclosed:
                close = re.compile(r"(?<!\\)\$\$" if opened.group() == "$$" else r"\\\]")
                if (shut := close.search(text, opened.end(), stop)) is None:
                    # No later opening of its kind closes either.
                    unclosed.add(opened.group())
                elif not _BLANK_LINE.search(text, opened.end(), shut.start()):
                    end = shut.end()
            if end is None:
                at = opened.end()
                continue
            display.append((opened.start(), end, "math"))
            at = end
    taken += display
    blank, code = True, False
    spans, covering = sorted(taken), 0
    for line, start, end in zip(lines, starts, starts[1:]):
        # The spans are apart and in order: the first that ends after the line starts is the only one it may meet.
        while covering < len(spans) and spans[covering][1] <= start:
            covering += 1
        inside = covering < len(spans) and spans[covering][0] < end
        if not inside and line.strip() and _INDENTED_LINE.match(line) and (blank or code):
            taken.append((start, end, "literal"))
            code = True
        elif not inside and _REFERENCE_LINE.match(line):
            taken.append((start, end, "literal"))
            code = False
        else:
            code = False
        blank = not line.strip()
    for start, stop in list(free(taken)):
        taken += [(begin, end, "literal") for begin, end in inline_literals(text, start, stop)]
    for start, stop in list(free(taken)):
        at = start
        while (formula := _FORMULA.search(text, at, stop)) is not None:
            if _BLANK_LINE.search(formula.group()):
                at = formula.start() + 1
                continue
            taken.append((formula.start(), formula.end(), "math"))
            at = formula.end()
    for start, stop in list(free(taken)):
        for found in _ADDRESS.finditer(text, start, stop):
            if found.group("destination") is None or LINK_TARGET.fullmatch(found.group("destination")):
                taken.append((found.start(), found.end(), "literal"))
    parts: list[tuple[str, str]] = []
    at = 0
    for start, end, kind in sorted(taken):
        for piece_kind, piece in (("prose", text[at:start]), (kind, text[start:end])):
            if not piece:
                continue
            if parts and parts[-1][0] == piece_kind:
                parts[-1] = (piece_kind, parts[-1][1] + piece)
            else:
                parts.append((piece_kind, piece))
        at = end
    if at < len(text):
        if parts and parts[-1][0] == "prose":
            parts[-1] = ("prose", parts[-1][1] + text[at:])
        else:
            parts.append(("prose", text[at:]))
    return parts


def environment_ends(text: str, start: int, stop: int) -> dict[int, int]:
    """Where each LaTeX environment that opens in text[start:stop] ends, environments of its name nested in it included,
    by where it opens; an environment that does not end there is absent. All tags are read once, each name paired on
    a stack of its own."""
    ends: dict[int, int] = {}
    opened: dict[str, list[int]] = defaultdict(list)
    for tag in _ENVIRONMENT_TAG.finditer(text, start, stop):
        if tag.group(1) == "begin":
            opened[tag.group(2)].append(tag.start())
        elif opened[tag.group(2)]:
            ends[opened[tag.group(2)].pop()] = tag.end()
    return ends


def code_spans(text: str, start: int = 0, stop: int | None = None) -> list[tuple[int, int]]:
    """The code spans in text[start:stop], as the site's Markdown reads them (Python-Markdown's BACKTICK_RE: a run of
    backticks opens a span, closed by the first later run of the same length; tried from the run's longest length
    down, so an opening run that none closes in full opens with fewer backticks, the rest shown as code), none across
    a blank line. A backtick after an odd number of backslashes opens nothing. In time O(n log n): each length of each
    run is looked up once."""
    stop = len(text) if stop is None else stop
    runs = [(run.start(), run.end()) for run in _BACKTICK_RUN.finditer(text, start, stop)]
    by_length: dict[int, list[int]] = defaultdict(list)
    for index, (begin, end) in enumerate(runs):
        by_length[end - begin].append(index)
    blanks = [blank.start() for blank in _BLANK_LINE.finditer(text, start, stop)]
    spans, index = [], 0
    while index < len(runs):
        begin, end = runs[index]
        slashes = begin
        while slashes > start and text[slashes - 1] == "\\":
            slashes -= 1
        opening = begin + (begin - slashes) % 2
        after = bisect.bisect_left(blanks, begin)
        limit = blanks[after] if after < len(blanks) else stop
        closer = None
        for length in range(end - opening, 0, -1):
            later = by_length[length]
            found = bisect.bisect_right(later, index)
            if found < len(later) and runs[later[found]][1] <= limit:
                closer = later[found]
                break
        if closer is None:
            index += 1
            continue
        spans.append((opening, runs[closer][1]))
        index = closer + 1
    return spans


def inline_literals(text: str, start: int, stop: int) -> list[tuple[int, int]]:
    """The code spans, HTML comments and autolinks in text[start:stop], read in source order, so that whichever opens
    first takes the text up to its end and nothing inside it opens another: a code span as code_spans reads it, a
    comment closed at the first `-->`, an autolink; none across a blank line. In time O(n log n): each length of each
    backtick run is looked up once, and the next `<` and the next `-->` are each looked for once as the scan moves
    on."""
    runs = [(run.start(), run.end()) for run in _BACKTICK_RUN.finditer(text, start, stop)]
    by_length: dict[int, list[int]] = defaultdict(list)
    for index, (begin, end) in enumerate(runs):
        by_length[end - begin].append(index)
    blanks = [blank.start() for blank in _BLANK_LINE.finditer(text, start, stop)]

    def limit(at: int) -> int:
        after = bisect.bisect_left(blanks, at)
        return blanks[after] if after < len(blanks) else stop

    found, at, run, angle, close = [], start, 0, -1, -1
    while at < stop:
        while run < len(runs) and runs[run][0] < at:
            run += 1
        if angle < at:
            angle = text.find("<", at, stop)
            angle = stop if angle < 0 else angle
        tick = runs[run][0] if run < len(runs) else stop
        if tick >= stop and angle >= stop:
            break
        if tick < angle:
            begin, end = runs[run]
            slashes = begin
            while slashes > start and text[slashes - 1] == "\\":
                slashes -= 1
            opening, closer, bound = begin + (begin - slashes) % 2, None, limit(begin)
            for length in range(end - opening, 0, -1):
                later = by_length[length]
                after = bisect.bisect_right(later, run)
                if after < len(later) and runs[later[after]][1] <= bound:
                    closer = later[after]
                    break
            if closer is None:
                run, at = run + 1, end
                continue
            found.append((opening, runs[closer][1]))
            run, at = closer + 1, runs[closer][1]
            continue
        begin, end = angle, None
        if text.startswith("<!--", begin):
            if close < begin + 4:
                close = text.find("-->", begin + 4, stop)
                close = stop if close < 0 else close
            end = close + 3 if close + 3 <= stop else None
        elif autolink := _AUTOLINK.match(text, begin, stop):
            end = autolink.end()
        if end is None or limit(begin) < end:
            at = begin + 1
            continue
        found.append((begin, end))
        at = end
    return found


def plain_prose(text: str, left: str | None = "", right: str | None = "") -> str:
    """Docstring prose, outside code, links and formulas (markdown_spans), kept from reading as markup the site
    refuses, which would show the whole page as typed, or as emphasis it does not mean: a brace, as in plain-text math
    such as z•_{rec}x or B_{n+1}, which reads as an attribute list, is escaped; a `<` before a letter, as in j<a or
    j>b, which reads as an HTML tag, takes a space after it; and the underscore of a subscript, as in ∑_{i}X_{i,j}, is
    escaped (subscript_underscores). They read the same on the page. *left* and *right* say what is next to the
    prose: the text's edge (""), or a part the escapes leave be (None)."""
    text = re.sub(r"<(?=[A-Za-z/!?])", "< ", re.sub(r"(?<!\\)([{}])", r"\\\1", text))
    return subscript_underscores(text, left, right)


def subscript_underscores(text: str, left: str | None = "", right: str | None = "") -> str:
    """*text* with each underscore or asterisk escaped that Markdown would take for emphasis where the text means
    none, and drop: the underscore of a subscript, before a brace (X_{i}, X_\\{i\\}) or after a sign or a closing
    mark that prose puts before no emphasis (∑_q, z•_X, (XB)_q), and an asterisk within a formula written as text
    (G*H, χ̄*_A). What stays: the marks that open and close emphasis as prose writes it, paired within a paragraph
    (_word_, “_word_”, _What Is Mathematics?_., **Title.**), an underscore within a word (snake_case, E_R, B_1), a
    mark before a space (a list's bullet, a * b), an escaped one, and one next to code or a formula (*left*,
    *right*: see plain_prose)."""
    def at(index: int) -> str | None:
        return text[index] if 0 <= index < len(text) else (left if index < 0 else right)

    def boundary(char: str | None) -> bool:
        return char == "" or (char is not None and (char.isspace() or char in "\"'"
                                                   or unicodedata.category(char) in ("Ps", "Pi")))

    def closing(char: str | None, alone: bool = False) -> bool:
        # After a mark that closes emphasis: a space, the end, or punctuation; for a mark no opener pairs, punctuation
        # that opens nothing, as a group's "(" after a product's star (a*(b+c)) does.
        if char is None or char == "" or char.isspace():
            return char is not None
        return unicodedata.category(char)[0] == "P" and not (alone and unicodedata.category(char) in ("Ps", "Pi"))

    # The runs of marks that open and close emphasis as prose writes it, paired within a paragraph.
    runs = [(found.start(), found.end()) for found in re.finditer(r"(?<!\\)(?:_+|\*+)", text)]
    paired: set[int] = set()
    opened: dict[str, tuple[int, int] | None] = {"_": None, "*": None}
    paragraph = 0
    for start, end in runs:
        if (blank := _BLANK_LINE.search(text, paragraph, start)) is not None:
            opened = {"_": None, "*": None}
            paragraph = blank.end()
        mark, before, after = text[start], at(start - 1), at(end)
        if (run := opened[mark]) is not None and end - start == run[1] - run[0] and before not in (None, "") \
                and not before.isspace() and closing(after) and after != "{":
            paired |= {*range(*run), *range(start, end)}
            opened[mark] = None
        elif boundary(before) and after not in (None, "") and not after.isspace() and after not in "_*{\\":
            opened[mark] = (start, end)
    out = []
    for index, char in enumerate(text):
        before, after = at(index - 1), at(index + 1)
        if char not in "_*" or before == "\\" or index in paired:
            out.append(char)
        elif before is None or after is None:
            out.append(char)
        elif char == "_":
            if after[:1] in ("{", "\\"):
                out.append("\\_")
            elif not before or not after or before.isspace() or after.isspace() or before.isalnum() \
                    or before == "_" or boundary(before):
                out.append(char)
            else:
                out.append("\\_")
        elif not after or after.isspace() or after == "*" or before == "*" or boundary(before) \
                or (not before.isspace() and closing(after, alone=True) and after != "_"):
            # A star before a space (a bullet, a * b), or one that may open or close emphasis, as prose writes it.
            out.append(char)
        else:
            out.append("\\*")
    return "".join(out)


# Where something other than code may start: a block comment, a line comment, a string, a character, a raw string.
_LEXEME = re.compile(r'/-|--|"|\'|(?<![\w\'!?])r#*"')
# The same, with the braces that open and close a term embedded in an interpolated string.
_LEXEME_IN_TERM = re.compile(r'/-|--|"|\'|(?<![\w\'!?])r#*"|[{}]')
_STRING_TAIL = re.compile(r'(?:[^"\\]|\\.)*"', re.S)
_CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\\n'])'")
_BLOCK = re.compile(r"/-|-/")
# The tokens after which a string is interpolated, as Lean's grammar has them: `s!`, `m!` and `f!`, and
# `throwError`, `throwErrorAt <term>`, `dbg_trace` and `trace[...]`; whitespace and comments may separate them
# from the string. Other `name!` macros, such as `panic!`, take an ordinary string.
_INTERPOLATING = re.compile(
    r"(?<![\w'.!?])(?:[smf]!|throwError|dbg_trace|trace\[[^\]\n]*\]|throwErrorAt\s+(?:[^\s()\"]+|\([^()]*\)))\s*$")


def _blank(text: str) -> str:
    return re.sub(r"[^\n]", " ", text)


@functools.lru_cache(maxsize=8)
def code_only(text: str) -> str:
    """The Lean source with every comment and literal blanked out, keeping its lines and columns.

    It reads the source as Lean's lexer does: block comments nest, so a docstring that shows a documented
    example stays one comment; a line comment runs to the end of its line; string literals, raw strings and
    character literals may span lines and hide comment markers and declaration-looking text; a prime that
    ends a name (`h'`) starts no character literal; and the terms embedded in an interpolated string
    (`s!"…{term}…"`) are code, which stays, with their own strings and braces.
    """
    out: list[str] = []
    n = len(text)

    def read_so_far(significant: int = 1000) -> str:
        # What is read so far, back to `significant` characters that are not blank, with each blank run (blanked
        # comments included) shortened to one space: trivia of any length keeps the tokens before a string.
        pieces, count = [], 0
        for piece in reversed(out):
            pieces.append(piece)
            count += len(piece) - piece.count(" ") - piece.count("\n") - piece.count("\t")
            if count >= significant:
                break
        return re.sub(r"\s+", " ", "".join(reversed(pieces)))

    def code(i: int, in_term: bool) -> int:
        # Code from i: to the end, or, in a term embedded in a string, past the brace that closes it.
        depth = 0
        lexemes = _LEXEME_IN_TERM if in_term else _LEXEME
        while i < n:
            match = lexemes.search(text, i)
            if match is None:
                out.append(text[i:])
                return n
            start, lexeme = match.start(), match.group()
            out.append(text[i:start])
            if lexeme in "{}":
                out.append(lexeme)
                if lexeme == "}":
                    if depth == 0:
                        return start + 1
                    depth -= 1
                else:
                    depth += 1
                i = start + 1
                continue
            if lexeme == "/-":
                count, end = 1, n
                for mark in _BLOCK.finditer(text, start + 2):
                    count += 1 if mark.group() == "/-" else -1
                    if count == 0:
                        end = mark.end()
                        break
            elif lexeme == "--":
                end = text.find("\n", start)
                end = n if end < 0 else end
            elif lexeme == '"':
                if _INTERPOLATING.search(read_so_far()):
                    i = interpolated(start)
                    continue
                tail = _STRING_TAIL.match(text, start + 1)
                end = tail.end() if tail else n
            elif lexeme == "'":
                char = None if start and (text[start - 1].isalnum() or text[start - 1] in "_'!?") else _CHAR.match(text, start)
                if char is None:
                    out.append("'")
                    i = start + 1
                    continue
                end = char.end()
            else:  # a raw string, r"..." or r#"..."# with as many closing hashes as opening ones
                close = '"' + "#" * (len(lexeme) - 2)
                end = text.find(close, match.end())
                end = n if end < 0 else end + len(close)
            out.append(_blank(text[start:end]))
            i = end
        return n

    def interpolated(start: int) -> int:
        # An interpolated string from its opening quote: its text is blanked, its embedded terms are code.
        i = segment = start + 1
        out.append(" ")
        while i < n:
            c = text[i]
            if c == "\\":
                i += 2
            elif c == '"':
                out.append(_blank(text[segment:i + 1]))
                return i + 1
            elif c == "{":
                out.append(_blank(text[segment:i]) + "{")
                i = segment = code(i + 1, True)
            else:
                i += 1
        out.append(_blank(text[segment:n]))
        return n

    code(0, False)
    return "".join(out)


def without_comments(text: str) -> str:
    """The Lean source without its comments and literals (blanked, so that no two tokens join)."""
    return code_only(text)


def code_lines(lines: list[str]) -> list[str]:
    """The lines with every comment and literal blanked out (see code_only), keeping their number and columns."""
    return code_only("\n".join(lines)).split("\n")


def attribute_opening(lines: list[str], end: int) -> int | None:
    """The line where the attribute `@[...]` that closes on line `end` opens, when it spans several lines.

    A multi-line attribute, such as `@[to_additive` followed by the additive declaration's own docstring and
    a closing `]`, sits between a declaration and its docstring. Its brackets balance only at its first line,
    which starts with `@[`; a line whose brackets balance without that start ends something else.
    """
    if not lines[end].rstrip().endswith("]"):
        return None
    depth = 0
    for start in range(end, -1, -1):
        depth += lines[start].count("]") - lines[start].count("[")
        if depth <= 0:
            return start if depth == 0 and lines[start].lstrip().startswith("@[") else None
    return None


def docstring_before(lines: list[str], number: int) -> str | None:
    """The `/-- ... -/` docstring attached to the declaration on line `number`.

    Only the comment that closes just above the declaration counts, found by
    matching nested `/-` and `-/` as Lean does: a `/-!` heading or a plain
    comment there means the declaration has no docstring, and the search must
    not run past it to an earlier docstring.
    """
    end = number - 1
    while end >= 0:
        if not lines[end].strip() or lines[end].lstrip().startswith("@["):
            end -= 1
            continue
        opening = attribute_opening(lines, end)
        if opening is None:
            break
        end = opening - 1
    if end < 0 or not lines[end].rstrip().endswith("-/"):
        return None
    depth = 0
    for start in range(end, -1, -1):
        for match in reversed(list(COMMENT_DELIMITER.finditer(lines[start]))):
            depth += 1 if match.group() == "-/" else -1
            if depth == 0:
                if not lines[start].startswith("/--", match.start()):
                    return None
                block = "\n".join(lines[start : end + 1])
                return textwrap.dedent(block[match.start() + 3 : block.rindex("-/")]).strip() or None
    return None


def humanize(name: str) -> str:
    text = " ".join(re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", name.replace("_", " ")).split())
    return text[:1].upper() + text[1:]


# A verdict name's remainder that names no result of its own ("conjecture", "statement_2"): the page is titled by
# the namespace, the problem it states, instead; a numbered one keeps its number.
GENERIC_REMAINDER = re.compile(r"(?i:conjecture|statement|claim|question|problem|hypothesis|theorem|result|answer)"
                               r"(?P<which>\d+|_(?:\d+|one|two|three|four|five|six|seven|eight|nine|ten|[ivx]+|[a-c])"
                               r"|One|Two|Three|Four|Five|[IVX]+)?")


def name_title(short: str, name: str = "", declared=(), folder: tuple[str, ...] = ()) -> str:
    """The title a declaration's page takes from its name, when its docstring opens with no bold title.

    A name that gives a verdict, `X_refuted` or `X_holds`, titles the page by what it states, never by the verdict:
    the negation of X, or X itself. When X names nothing of its own (`conjecture_holds`), the namespace of the full
    *name* stands for it, less a trailing `Wanted`: `KotheConjectureWanted.conjecture_refuted` gives "Negation of Kothe
    Conjecture". Otherwise `X_holds` is "X (claim)" when its module also declares an X (in *declared*, the last name
    components of the module's declarations), the proposition it asserts, whose own page "X" it then repeats exactly.
    Other titles split a number from the word before it ("Erdos Problem 920", but "PSL2", "L1"), and one that would
    repeat its folder's own title (one of *folder*, spaces and case aside) is a claim too."""
    def spaced(text: str) -> str:
        return re.sub(r"(?<=[A-Za-z]{2}[a-z])(?=\d)", " ", humanize(text))

    def key(text: str) -> str:
        return "".join(text.split()).casefold()

    for suffix, prefix in (("_refuted", "Negation of "), ("_holds", "")):
        rest = short.removesuffix(suffix)
        if rest == short or not humanize(rest):
            continue
        parts = name.split(".")
        space = spaced(parts[-2].removesuffix("Wanted")) if len(parts) > 1 else ""
        if space and (generic := GENERIC_REMAINDER.fullmatch(rest)):
            title = prefix + space + (f" ({spaced(rest).lower()})" if generic.group("which") else "")
        elif not prefix and rest in declared:
            return humanize(rest) + " (claim)"
        else:
            title = prefix + spaced(rest)
        return title + (" (claim)" if key(title) in {key(f) for f in folder} else "")
    return humanize(short)


def label_rest(text: str, bold: re.Match) -> str | None:
    """What follows the bold run *bold* that opens *text*, when the run is a label of its own: it ends with a stop
    ("**Title.** The statement", "**Title**: the statement") or with its line, as sync_wiki.without_title_lead reads
    one. None when a sentence goes on from it ("**Title** holds when ..."), which must stay whole. What follows a
    colon starts its sentence, so it gets a capital."""
    lead, rest = bold.group("title").rstrip(), text[bold.end():]
    stop = lead[-1] if lead.endswith((".", ":")) else rest[:1] if rest[:1] in (".", ":") else ""
    if stop and not lead.endswith((".", ":")):
        rest = rest[1:]
    if not stop and rest[:1] not in ("", "\n"):
        return None
    rest = rest.lstrip(" \t\n")
    if rest[:1].islower():
        if stop != ":":
            return None
        rest = rest[0].upper() + rest[1:]
    return rest


def topic_title(name: str) -> str:
    """Implementation workflow suffixes are provenance, not mathematical titles."""
    return humanize(name.removesuffix("Wanted"))


def load_taxonomy() -> dict:
    taxonomy = json.loads(TAXONOMY.read_text(encoding="utf-8"))
    if taxonomy.get("schema") != TAXONOMY_SCHEMA:
        raise SystemExit(f"{TAXONOMY.relative_to(ROOT)}: expected schema {TAXONOMY_SCHEMA}")
    return taxonomy


def taxonomy_folders(specs: list, prefix: str = ""):
    """Each field of *specs*, a subject's `fields`, and below it its subfields, which may hold `subfields` of their
    own to any depth: each folder's path below the subject (`field`, `field/subfield`, ...) and its entry, in the
    taxonomy's order, a folder before the folders it holds."""
    for spec in specs:
        path = f"{prefix}{spec['slug']}"
        yield path, spec
        yield from taxonomy_folders(spec.get("subfields", []), f"{path}/")


# A topic folder's name a placement may give (topic_folders): a slug, as slugify writes one, of any length a folder name
# can have.
FOLDER_NAME = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")


def topic_folders(placements: dict, subjects: dict | None = None) -> dict[tuple[str, str], str]:
    """The folder each topic's pages go in that a placement names with its optional `folder` key, by the topic's field
    and title: a topic with no such key takes its title's slug (slugify), as before. A topic whose title is longer than
    slugify's limit can so keep the folder an editor made for its whole title; the folder must exist right in the field
    (missing_folders, which the sync and the batch check before they write). The run stops on a name that is no
    slug, a part's or a folder page's, or longer than a folder name can be; on placements of one topic that name
    different folders; on a name that another topic of the field has or would be numbered to (its title's slug, or
    that slug and a number), as two topics would then share or swap a folder; on a folder in a subject's
    `not-yet-classified/` field, whose topics the wiki makes for modules no placement covers, by their titles; and,
    with the taxonomy's *subjects*, on a name one of the field's subfields has, or a topic named as its field, whose
    pages go on the field's own page."""
    where = TAXONOMY.relative_to(ROOT) if TAXONOMY.is_relative_to(ROOT) else TAXONOMY
    found: dict[tuple[str, str], str] = {}
    for key, spot in sorted(placements.items()):
        if not isinstance(spot, dict) or "folder" not in spot:
            continue
        folder = spot["folder"]
        topic = (spot["to"], spot["title"])
        if (not isinstance(folder, str) or not FOLDER_NAME.fullmatch(folder) or re.fullmatch(r"part-\d+", folder)
                or folder in RESERVED_SLUGS or len(folder.encode()) > 255):
            raise SystemExit(f"{where}: the placement of {key} names the folder {folder!r}, which is no folder name a "
                             "topic can take")
        if found.setdefault(topic, folder) != folder:
            raise SystemExit(f"{where}: the placements of topic {topic[1]!r} in {topic[0]} name the folders "
                             f"{found[topic]!r} and {folder!r}")
        if topic[0].split("/")[1:] == [UNPLACED["slug"]]:
            raise SystemExit(f"{where}: the placement of {key} names the folder {folder!r} in {topic[0]}, where the "
                             "wiki makes a topic for each module no placement covers: name a folder only in a field "
                             "of the taxonomy")
    topics = {(spot["to"], spot["title"]) for spot in placements.values() if isinstance(spot, dict) and "to" in spot}
    fields: dict[str, tuple[str, set[str]]] = {}
    for subject, entry in ((subjects or {}).items()):
        for path, spec in taxonomy_folders(entry.get("fields", []) if isinstance(entry, dict) else []):
            fields[f"{subject}/{path}"] = (spec["title"], {sub["slug"] for sub in spec.get("subfields", [])})
    for (to, title), folder in sorted(found.items()):
        for other in sorted(topics):
            if other[0] != to or other == (to, title):
                continue
            theirs = found.get(other) or slugify(other[1])
            if folder == theirs or re.fullmatch(re.escape(slugify(other[1])) + r"-\d+", folder):
                raise SystemExit(f"{where}: topic {title!r} in {to} names the folder {folder!r}, which topic "
                                 f"{other[1]!r} of the field has or would be numbered to")
        if to in fields and (folder in fields[to][1] or same_title(title, fields[to][0])):
            raise SystemExit(f"{where}: topic {title!r} in {to} names the folder {folder!r}, which "
                             + ("a subfield of the field has" if folder in fields[to][1] else
                                "it cannot have: a topic named as its field has its pages on the field's own page"))
    return found


def missing_folders(folders: dict[tuple[str, str], str], has_folder_page, is_card=lambda folder: False) -> list[str]:
    """The folders the placements name (*folders*, topic_folders) that are no existing folder right in their field: a
    placement names only a folder an editor made, `<to>/<folder>/` with its folder page, never one within a part
    (*has_folder_page* telling whether a folder, by path from the roadmap, has its README.md, tracked), nor a card
    (*is_card*), which holds only the statements its editors place in it (docs/graph/cards.md)."""
    problems = []
    for (to, title), folder in sorted(folders.items()):
        if not has_folder_page(f"{to}/{folder}"):
            problems.append(f"topic {title!r} in {to} names the folder {folder!r}, which is no folder right in {to} "
                            "with its folder page: a placement names only a folder that exists there")
        elif is_card(f"{to}/{folder}"):
            problems.append(f"topic {title!r} in {to} names the folder {folder!r}, which is a card: a card holds only "
                            "the statements its editors place in it, so a placement names no card")
    return problems


def placement(module: tuple[str, ...], placements: dict) -> tuple[str, dict] | None:
    """The taxonomy entry for a module: its own, else that of its nearest placed directory."""
    for end in range(len(module), 0, -1):
        key = "/".join(module[:end])
        if key in placements:
            return key, placements[key]
    return None


def names_a_work(citation: str) -> bool:
    """Whether a citation says more than internal ids such as concept `jis_sem_…`, which name no work a reader can find."""
    if not re.search(r"`[^`]*\bjis_\w+`", citation):
        return True
    words = re.findall(r"[A-Za-z]{3,}", re.sub(r"`[^`]*`", " ", citation))
    return any(word.lower() not in ID_WORDS for word in words)


_BIB_KEY = r"[A-Za-z][A-Za-z0-9_-]*"
_BIB_ENTRY = re.compile(rf"(?m)^\s*@[A-Za-z]+\s*\{{\s*({_BIB_KEY})\s*,")
_BIB_URL = re.compile(r'(?mi)^[ \t]*url[ \t]*=[ \t]*(?:\{([^}\n]*)\}|"([^"\n]*)")[ \t]*,?[ \t]*$')
_CITATION = re.compile(rf"(?<![\\!])\[([^\[\]]+)\][ \t]*\[({_BIB_KEY})\]")


@functools.cache
def bibliography_urls(path: Path) -> dict[str, str]:
    """Read keys and one-line URL fields from the repository bibliography, leaving BibTeX metadata alone."""
    text = path.read_text(encoding="utf-8")
    entries = list(_BIB_ENTRY.finditer(text))
    urls = {}
    for i, entry in enumerate(entries):
        key = entry[1]
        if key in urls:
            raise ValueError(f"Duplicate bibliography key: {key}")
        end = entries[i + 1].start() if i + 1 < len(entries) else len(text)
        fields = _BIB_URL.findall(text[entry.end():end])
        if len(fields) != 1:
            raise ValueError(f"Bibliography key {key} needs one URL field on its own line")
        url = fields[0][0] or fields[0][1]
        if not re.fullmatch(r"https?://[^\s<>\\]+", url):
            raise ValueError(f"Bibliography key {key} needs an HTTP(S) URL")
        urls[key] = url
    return urls


@functools.cache
def repository_bibliography_urls(root: Path) -> dict[str, str]:
    """URLs by key from `docs/references.bib` and from the one-entry files `docs/references/<key>.bib`.

    Each file in `docs/references/` holds exactly the entry its name gives, the folder holds no other file
    (hidden files such as `.DS_Store` aside, though a hidden `.bib` file is an error), and no key appears twice,
    even in another case, so pull requests that add different sources never edit the same lines."""
    shared = root / "docs" / "references.bib"
    urls = dict(bibliography_urls(shared)) if shared.is_file() else {}
    seen = {}
    for key in urls:
        if key.casefold() in seen:
            raise ValueError(f"Duplicate bibliography key: {key} (also {seen[key.casefold()]})")
        seen[key.casefold()] = key
    folder = root / "docs" / "references"
    for path in sorted(folder.iterdir()) if folder.is_dir() else []:
        if path.name.startswith(".") and not path.name.lower().endswith(".bib"):
            continue
        if path.suffix != ".bib" or path.name.startswith(".") or not path.is_file():
            raise ValueError(f"docs/references/ holds only <key>.bib files, not {path.name}")
        entry = bibliography_urls(path)
        if list(entry) != [path.stem]:
            raise ValueError(f"{path.name} must hold exactly one entry, with key {path.stem}")
        if path.stem.casefold() in seen:
            raise ValueError(f"Duplicate bibliography key: {path.stem} (also {seen[path.stem.casefold()]})")
        seen[path.stem.casefold()] = path.stem
        urls[path.stem] = entry[path.stem]
    return urls


def resolve_citation(citation: str) -> str:
    """Link known bibliography keys and leave other Markdown references as written."""
    def link(match: re.Match) -> str:
        label, key = match.groups()
        url = repository_bibliography_urls(ROOT).get(key)
        return match[0] if url is None else f"[{label}](<{url}>)"

    if not _CITATION.search(citation):
        return citation
    return "".join(_CITATION.sub(link, text) if kind == "prose" else text
                   for kind, text in markdown_spans(citation))


# The marker that opens a docstring paragraph of what a source claims beyond the declaration's statement: the paragraph
# leaves the statement and becomes the page's Remarks section (render_target).
SOURCE_CLAIMS = "Source claims:"
# The sentence a page's Remarks section opens with when its docstring gives it (BLUEPRINT).
REMARKS_OPENER = "The source's claims beyond the statement above."


class DocstringParts(NamedTuple):
    statement: str
    citations: list[str]
    remarks: list[str]


def source_items(text: str) -> list[str]:
    """The citations of the text after a `Sources:` marker: one per `- ` item when that text is a bulleted list (its
    first line an item; a line that does not open one goes on the item above), else the whole text as one."""
    lines = [line for line in text.splitlines() if line.strip()]
    if not lines or not lines[0].lstrip().startswith("- "):
        return [" ".join(text.split())]
    items: list[list[str]] = []
    for line in lines:
        if line.lstrip().startswith("- "):
            items.append([line.lstrip()[2:]])
        else:
            items[-1].append(line)
    return [joined for item in items if (joined := " ".join(" ".join(item).split()))]


def docstring_parts(doc: str) -> DocstringParts:
    """Separate the mathematical statement from its citations, from the paragraphs that say what its source claims
    beyond it (`Source claims:`) and from Lean-side notes."""
    statement, citations, remarks = [], [], []
    for paragraph in re.split(r"\n\s*\n", doc):
        if re.match(r"(?i)proves `?wanted`? entr", paragraph.strip()):
            continue
        if paragraph.strip().startswith(SOURCE_CLAIMS):
            if claim := paragraph.strip()[len(SOURCE_CLAIMS):].strip():
                remarks.append(claim)
            continue
        cite = re.search(r"(?m)^Sources?:\s*", paragraph)
        if cite:
            statement.append(paragraph[: cite.start()].strip())
            citations += [item for item in source_items(paragraph[cite.end() :]) if names_a_work(item)]
        else:
            statement.append(paragraph.strip())
    text = "\n\n".join(part for part in statement if part)
    return DocstringParts(text, citations, remarks) if text else DocstringParts(doc, [], [])


def remark_text(claim: str) -> str:
    """A `Source claims:` paragraph as the page's Remarks section shows it: written as the statement is, so that no
    line of it is read as a heading and opens another section."""
    return safe_math_markdown(page_body(claim))


def split_docstring(doc: str) -> tuple[str, list[str]]:
    """Separate the mathematical statement from its citations and Lean-side notes (see docstring_parts)."""
    parts = docstring_parts(doc)
    return parts.statement, parts.citations


def page_body(text: str) -> str:
    """A statement as a page's body: display math as paragraphs of its own, and no line read as a heading."""
    return "\n".join(
        "\\" + row if row.lstrip().startswith("#") else row
        for row in DISPLAY_MATH.sub(r"\n\n\1\n\n", text).strip().splitlines()
    )


def first_words(text: str, limit: int = 60) -> str:
    sentence = re.split(r"(?<=[.!?])\s", " ".join(text.split()), maxsplit=1)[0].rstrip(".")
    return sentence if len(sentence) <= limit else sentence[:limit].rsplit(" ", 1)[0] + "..."


_MODULE_HEADER = re.compile(r"^\s*module\s*$")
_SCOPE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?P<mods>(?:(?:public|private|noncomputable|meta)\s+)*)(?P<kind>section|namespace|mutual|end)\b"
    r"[ \t]*(?P<name>(?:«[^»\n]*»|[^\s«])*)")


def name_components(name: str) -> list[str] | None:
    """The components of a dotted Lean name, a quoted one («…») kept whole with its quotes; None if a quote is
    left open."""
    components, current, quoted = [], "", False
    for char in name:
        if char == "«":
            quoted = True
        elif char == "»":
            quoted = False
        if char == "." and not quoted:
            components.append(current)
            current = ""
        else:
            current += char
    components.append(current)
    return None if quoted else components


def scope_states(lines: list[str]) -> list[tuple[tuple[str, ...], bool]] | None:
    """For each line, the namespace in force (its components) and whether the innermost scope is public, that
    is, a `public section` or inside one (a nested `section`, `namespace` or `mutual` keeps the visibility around
    it). As in Lean, a dotted name opens or closes one scope per component: `namespace A.B` opens two, which
    `end B` and `end A`, or `end A.B`, close; only namespaces add to names.

    A quoted component («Auxiliary.Scope») counts as one. None when the scopes do not balance (an `end` with
    nothing to close) or a quote is left open; module_private_lines then fails open."""
    scopes: list[tuple[str | None, bool]] = []  # each open scope: its namespace component (None if none), public
    states: list[tuple[tuple[str, ...], bool]] = []
    # The state changes only on a line that opens or closes a scope.
    state: tuple[tuple[str, ...], bool] = ((), False)
    for line in code_lines(lines):
        # _SCOPE matches a line only where one of its keywords is.
        maybe = "end" in line or "section" in line or "namespace" in line or "mutual" in line
        scope = _SCOPE.match(line) if maybe else None
        if scope:
            kind, name = scope.group("kind"), scope.group("name")
            components = name_components(name) if name and kind != "mutual" else [""]
            if components is None or line[scope.end():].startswith("«"):  # a quote left open
                return None
            if kind == "end":
                if len(scopes) < len(components):
                    return None
                del scopes[len(scopes) - len(components):]
            else:
                inherited = scopes[-1][1] if scopes else False
                public = inherited or (kind == "section" and "public" in scope.group("mods").split())
                scopes.extend((component if kind == "namespace" else None, public) for component in components)
            state = (tuple(component for component, _ in scopes if component is not None), bool(scopes and scopes[-1][1]))
        states.append(state)
    return states


def module_private_lines(lines: list[str]) -> frozenset[int]:
    """The (0-based) lines where a declaration is private by module visibility: in a file that opens with
    `module`, outside every `public section` (see scope_states). A declaration written `public` or `private`
    says so itself.

    It fails open: in a file that is no module, or whose scopes scope_states cannot follow, no line is private,
    so a misread keeps a declaration rather than losing it.
    """
    code = code_lines(lines)
    first = next((line for line in code if line.strip()), "")
    if not _MODULE_HEADER.match(first):
        return frozenset()
    states = scope_states(lines)
    if states is None:
        return frozenset()
    return frozenset(number for number, (_, public) in enumerate(states) if not public)


def visible(match: re.Match, number: int, module_private: frozenset[int]) -> bool:
    """Whether a declaration line declares something public: neither written `private` nor private by module
    visibility (see module_private_lines). A wanted command written `private` is hidden like any other
    declaration. One not written `private` is kept even where module visibility would make it private:
    Batteries makes each one a private placeholder anyway, so module visibility says nothing about the
    statement it asks for."""
    mods = match.group("mods").split()
    if "private" in mods:
        return False
    return "public" in mods or match.group("kw") in WANTED or number not in module_private


_DOC_HEADING = re.compile(r"(?:/-!\s*)?#{1,3}\s+(.+?)\s*(?:-/)?$")
_OPENED = re.compile(r"(section|namespace)(?:\s+(\S+))?\s*$")
_CLOSED = re.compile(r"end(?:\s+(\S+))?\s*$")


def section_labels(lines: list[str]) -> list[tuple[str, str, str]]:
    """The doc heading, named section and namespace in force at each line.

    The first `/-!` block is the module docstring, which describes the whole
    file, so its headings do not divide the declarations below it.
    """
    heading, sections, namespaces, labels = "", [], [], []
    in_doc = header = False
    seen_doc = False
    for line in lines:
        stripped = line.strip()
        if stripped.startswith("/-!"):
            in_doc, header, seen_doc = True, not seen_doc, True
        if in_doc and not header:
            match = _DOC_HEADING.match(stripped)
            if match:
                heading = match.group(1)
        if in_doc and stripped.endswith("-/"):
            in_doc = False
        # Both patterns are anchored at the line's start: a line that starts otherwise matches neither.
        opened = _OPENED.match(line) if line.startswith(("section", "namespace")) else None
        if opened:
            (sections if opened.group(1) == "section" else namespaces).append(opened.group(2) or "")
        closed = _CLOSED.match(line) if line.startswith("end") else None
        if closed:
            name = closed.group(1) or ""
            if sections and sections[-1] == name:
                sections.pop()
            elif namespaces and namespaces[-1] == name:
                namespaces.pop()
        labels.append((heading, sections[-1] if sections else "", namespaces[-1] if namespaces else ""))
    return labels


def module_groups(items: list[Target]) -> list[str] | None:
    """Section titles for a module page: doc headings, else named sections, else namespaces."""
    for position in range(3):
        values = [item.sections[position] for item in items]
        if len({value for value in values if value}) < 2:
            continue
        # An unlabeled declaration after a labeled one would read as part of
        # the section above it; only a leading run may be unlabeled.
        first = next(index for index, value in enumerate(values) if value)
        if not all(values[first:]):
            continue
        titles = [value if position == 0 else humanize(value.split(".")[-1]) if value else "" for value in values]
        if any(title.lower() in RESERVED_HEADINGS for title in titles):
            return None
        return titles
    return None


def declaration_head(code: list[str], number: int):
    """The declaration match of code line *number*, or None. A head that stops after its keyword, its name on the
    next line (`public theorem_wanted` and then `foo : ...`), is read with that line joined to it."""
    match = V2_DECLARATION.match(code[number])
    if match is None or match.group("name") or code[number][match.end():].strip():
        return match
    following = next((line for line in code[number + 1:] if line.strip()), "")
    return V2_DECLARATION.match(code[number].rstrip() + " " + following.strip())


def declaration_heads(lines: list[str]):
    """(line number, match) for every declaration head in the source, at any indentation, read with comments and
    literals blanked out and with names continued on the next line (see declaration_head)."""
    code = code_lines(lines)
    for number in range(len(code)):
        # declaration_head reads a line further only when V2_DECLARATION matches it.
        match = declaration_head(code, number) if V2_DECLARATION.match(code[number]) else None
        if match:
            yield number, match


def declaration_lines(lines: list[str], indexed: frozenset[int] | set[int] = frozenset()):
    """(line number, match) for each declaration line: unindented, indented inside a `mutual` block, or indented
    on a line where the Lean index found a declaration (`indexed` holds 1-based line numbers), as under
    `open ... in` or in an indented section. Lines are read with their comments and literals blanked out, so
    text in a comment, docstring or string never counts, nor opens or closes a `mutual` block."""
    in_mutual = False
    code = code_lines(lines)
    for number, line in enumerate(code):
        stripped = line.strip()
        if stripped == "mutual":
            in_mutual = True
            continue
        if in_mutual and stripped == "end":
            in_mutual = False
            continue
        # declaration_head reads a line further only when V2_DECLARATION matches it.
        match = declaration_head(code, number) if V2_DECLARATION.match(line) else None
        if match and (in_mutual or not line[:1].isspace() or number + 1 in indexed):
            yield number, match


def module_heading(text: str) -> str:
    """The `# ` heading of a module's docstring, or "" if it has none."""
    heading = re.search(r"/-!\s*#[ \t]+([^\n]+)", text)
    return heading.group(1).removesuffix("-/").strip() if heading else ""


def load_library(library: str, index, taxonomy: dict, titles: dict | None = None) -> tuple[list[Target], dict]:
    """A library's articles. ``titles`` maps (file, name as written) to (title, docstring opening) pairs: a
    declaration whose docstring starts with that opening takes the title, unless a sibling in its file has it."""
    located = {
        (declaration.path, declaration.line): declaration
        for declaration in index.declarations.values()
        if module_parts(declaration.path)[:1] == (library,)
    }
    indexed_lines: dict[Path, set[int]] = defaultdict(set)
    declared_in: dict[Path, set[str]] = defaultdict(set)  # each module's declarations, by last name component
    for (path, line), declaration in located.items():
        indexed_lines[path].add(line)
        declared_in[path].add(declaration.name.split(".")[-1])
    targets: list[Target] = []
    summary = {"public": 0, "documented": 0, "instances": 0, "subjects": set(), "unsubjected": [], "unindexed": []}
    named_by_docstring: set[int] = set()
    used_titles: dict[Path, set[str]] = defaultdict(set)
    for path in sorted(library_folder(library).rglob("*.lean")):
        relative = under(path, ROOT)
        text = path.read_text()
        lines = text.splitlines()
        # Blanking comments and literals writes no word, so a source without the word has none to find.
        has_sorry = "sorry" in text and re.search(r"\bsorry\b", without_comments(text)) is not None
        module = module_parts(relative)
        module_title = module_heading(text)
        placed = placement(module, taxonomy["placements"])
        # The titles the module's own folder can have: its placement's, or its name's.
        folder_titles = (topic_title(module[-1]),
                         *([placed[1]["title"]] if placed and placed[0] == "/".join(module) else []))
        subject = placed[1]["to"].split("/")[0] if placed else LIBRARIES[library].get(module[1], module[1])
        if subject not in taxonomy["subjects"]:
            # A folder upstream just added waits for a subject; its modules get no pages until then, but the coverage
            # counts their declarations like any other.
            summary["unsubjected"].append(relative.as_posix())
            module_private = module_private_lines(lines)
            for number, match in declaration_lines(lines, indexed_lines[relative]):
                if not visible(match, number, module_private):
                    continue
                summary["public"] += 1
                if match.group("kw") == "instance":
                    summary["instances"] += 1
                elif docstring_before(lines, number) is not None:
                    summary["documented"] += 1
            continue
        labels = section_labels(lines)
        module_private = module_private_lines(lines)
        for number, match in declaration_lines(lines, indexed_lines[relative]):
            # A private declaration, written so or private by module visibility, gets no page and no count; a
            # page an editor already gave one keeps it, since its declaration still exists.
            if not visible(match, number, module_private):
                continue
            summary["public"] += 1
            if match.group("kw") == "instance":
                summary["instances"] += 1
                continue
            doc = docstring_before(lines, number)
            if doc is None:
                continue
            summary["documented"] += 1
            keyword, written = match.group("kw"), match.group("name")
            short = written.split(".")[-1]
            found = located.get((relative, number + 1))
            if found is None:
                # The Lean index lacks it (a name declared in two modules, which the index leaves unselected): no
                # page under a name reconstructed from the source; the declarations sync reports it for an editor.
                summary["unindexed"].append(f"{relative.as_posix()}:{number + 1} {written}")
                continue
            if found.keyword in WANTED:
                # Stated without a proof. A wanted definition stays unstated,
                # because Autoform counts a stated definition as defined.
                declaration, lean = WANTED[found.keyword], found.name
                statement, proof = found.keyword == "theorem_wanted", False
            else:
                declaration, lean = found.keyword, found.name
                is_data = declaration in DEFINITION_DECLARATIONS
                statement = not (is_data and has_sorry)
                proof = not is_data and not has_sorry
            parts = docstring_parts(doc)
            statement_text, citations = parts.statement, parts.citations
            shown_text = statement_text
            bold = BOLD_TITLE.match(statement_text)
            if bold and " ".join(bold.group("title").split()).rstrip(".") == humanize(short) != name_title(short, lean):
                # A bold title that only spells out a verdict name ("**Conjecture holds.**") is no title of its own.
                # The page leaves it out when it is a label of its own, and keeps a sentence that goes on from it
                # whole; the description keeps the whole statement either way (Target.shown).
                rest = label_rest(statement_text, bold)
                shown_text, bold = statement_text if rest is None else rest, None
            if bold:
                named_by_docstring.add(len(targets))
            # A bold name can wrap; a title must stay on its heading line.
            title = (" ".join(bold.group("title").split()).rstrip(".") if bold else
                     name_title(short, lean, declared_in[relative], folder_titles) or first_words(statement_text))
            if not bold and titles:
                opened = " ".join(doc.split())
                for name, opening in titles.get((relative.as_posix(), match.group("name")), []):
                    if opened.startswith(opening) and name.casefold() not in used_titles[relative]:
                        title = name
                        named_by_docstring.add(len(targets))
                        break
            used_titles[relative].add(title.casefold())
            summary["subjects"].add(subject)
            body = page_body(statement_text)
            targets.append(
                Target(
                    book=library,
                    idx=len(targets),
                    # As written, its square brackets included: "[a, b]" is not "(a, b)". Where a title is written
                    # into a page, its brackets are kept from opening links (title_heading, link_text).
                    title=title,
                    slug=slugify(humanize(short) or title, 40),
                    location=subject,
                    description=safe_math_markdown(body),
                    shown=None if shown_text == statement_text else safe_math_markdown(page_body(shown_text)),
                    declaration=declaration,
                    lean=lean,
                    statement=statement,
                    proof=proof,
                    names=[lean],
                    citations=citations,
                    remarks=[remark_text(claim) for claim in parts.remarks],
                    module=module,
                    module_title=module_title,
                    sections=labels[number],
                    line=number + 1,
                )
            )
    # A module with one article is usually named after its result: the taxonomy's title for it, if it has one.
    per_module: dict[tuple[str, ...], list[Target]] = defaultdict(list)
    for target in targets:
        per_module[target.module].append(target)
    for module, items in per_module.items():
        if len(items) == 1 and items[0].idx not in named_by_docstring:
            placed = placement(module, taxonomy["placements"])
            own = placed is not None and placed[0] == "/".join(module)
            items[0].title = placed[1]["title"] if own else humanize(module[-1])
    return targets, summary


def page_title(heading: str) -> str | None:
    """A module docstring's heading as a page title, code marks dropped; None if it holds math or a Lean name."""
    if "$" in heading or any("." in span for span in re.findall(r"`([^`]*)`", heading)):
        return None
    title = heading.replace("`", "")
    return title if 0 < len(title) <= 90 and title[0].isupper() else None


def articles(node: Container | Target) -> list[Target]:
    return [node] if isinstance(node, Target) else [child for child in walk(node) if isinstance(child, Target)]


def strongly_connected(nodes: list[int], uses: list[Counter]) -> list[set[int]]:
    """The strongly connected groups of ``nodes`` under ``uses`` (Tarjan), groups that use no others first."""
    inside = set(nodes)
    index: dict[int, int] = {}
    low: dict[int, int] = {}
    stack: list[int] = []
    groups: list[set[int]] = []
    for root in nodes:
        if root in index:
            continue
        index[root] = low[root] = len(index)
        stack.append(root)
        work = [(root, iter([used for used in uses[root] if used in inside]))]
        while work:
            node, edges = work[-1]
            for used in edges:
                if used not in index:
                    index[used] = low[used] = len(index)
                    stack.append(used)
                    work.append((used, iter([other for other in uses[used] if other in inside])))
                    break
                if used in stack:
                    low[node] = min(low[node], index[used])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[node])
                if low[node] == index[node]:
                    group = set()
                    while not group or node not in group:
                        group.add(stack.pop())
                    groups.append(group)
    return groups


def dependency_order(nodes: list, lead: tuple = ()) -> list:
    """Siblings in reading order: each after the siblings its articles use.

    A sibling uses another when one of its articles depends, in statement or
    proof, on one of the other's. Single articles that a sibling page uses lead,
    with those in ``lead``, then the pages, then the other articles, so the list
    that shows them never puts an article between two sub-pages. A single that
    uses a page, or a single that does, follows the pages instead. Ties keep the
    given order; within a cycle, the sibling that uses the least of it goes first.
    """
    owner = {id(target): position for position, node in enumerate(nodes) for target in articles(node)}
    uses: list[Counter] = [Counter() for _ in nodes]
    for position, node in enumerate(nodes):
        for target in articles(node):
            for other in (*target.depends, *target.proof_depends):
                used = owner.get(id(other), position)
                if used != position:
                    uses[position][used] += 1
    pages = [position for position, node in enumerate(nodes) if isinstance(node, Container)]
    chosen = {id(node) for node in lead}
    leading: set[int] = set()
    frontier = [used for page in pages for used in uses[page] if isinstance(nodes[used], Target)]
    frontier += [position for position, node in enumerate(nodes) if id(node) in chosen and isinstance(node, Target)]
    while frontier:
        position = frontier.pop()
        if position not in leading:
            leading.add(position)
            frontier += [used for used in uses[position] if isinstance(nodes[used], Target)]
    blocked = {position for position in leading if any(used in pages for used in uses[position])}
    while more := {position for position in leading - blocked if any(used in blocked for used in uses[position])}:
        blocked |= more
    leading -= blocked

    def ordered(group: list[int]) -> list[int]:
        rest, result = list(group), []
        while rest:
            inside = set(rest)
            waiting = {position: sum(count for used, count in uses[position].items() if used in inside) for position in rest}
            pick = next((position for position in rest if not waiting[position]), None)
            if pick is None:
                # A cycle: the first group that uses nothing else left, and in it the sibling that uses the least of it.
                cycles = [group for group in strongly_connected(rest, uses) if all(used in group for position in group for used in uses[position] if used in inside)]
                cycle = min(cycles, key=lambda group: min(rest.index(position) for position in group))
                pick = min((position for position in rest if position in cycle),
                           key=lambda position: sum(count for used, count in uses[position].items() if used in cycle))
            result.append(pick)
            rest.remove(pick)
        return result

    singles = [position for position, node in enumerate(nodes) if isinstance(node, Target)]
    order = ordered([p for p in singles if p in leading]) + ordered(pages) + ordered([p for p in singles if p not in leading])
    return [nodes[position] for position in order]


def directory_pages(targets: list[Target], depth: int) -> list:
    """The directories and modules below a placed path, as pages, the way the Lean lays them out."""
    root: dict = {"dirs": {}, "modules": defaultdict(list)}
    for target in targets:
        node = root
        parts = target.module[depth:] or target.module[-1:]
        for part in parts[:-1]:
            node = node["dirs"].setdefault(part, {"dirs": {}, "modules": defaultdict(list)})
        node["modules"][parts[-1]].append(target)

    def build(node: dict, at: tuple[str, ...]) -> list:
        children: list = []
        for name in sorted(node["dirs"]):
            # As in Mathlib, Foo.lean beside Foo/ introduces the directory: its heading titles the page and its articles lead it.
            umbrella = module_source((*at, name))
            title = page_title(module_heading(umbrella.read_text())) if umbrella.is_file() else None
            own = node["modules"].pop(name, [])
            children.append(chunk(title or topic_title(name), slugify(humanize(name)), own + build(node["dirs"][name], (*at, name)), ranges=False))
        for name in sorted(node["modules"]):
            items = node["modules"][name]
            if len(items) == 1:
                children.append(items[0])
                continue
            title = page_title(items[0].module_title) or topic_title(name)
            children.append(module_page(title, items, module_groups(items)))
        return dependency_order(children)

    return build(root, targets[0].module[:depth])


def module_page(title: str, items: list[Target], groups: list[str] | None) -> Container:
    """One page of declarations in source order."""
    if len(items) <= MAX_MODULE_CHILDREN:
        page = Container(title, slugify(title), items, groups=groups)
    else:
        page = chunk(title, slugify(title), items)
    page.navigation = "module"
    return page


def topic_node(title: str, members: dict[str, list[Target]], folder: str | None = None) -> Container | Target:
    """A topic: the declarations of its modules, or the pages of a placed directory, in the folder a placement names
    (*folder*, topic_folders), a topic of one page too, else in one named for its title, or right in the field for a
    topic of one page.

    Placements that share a field and a title arrive here together; that is how
    a WantedExt statement file joins the development it belongs to.
    """
    slug = folder or slugify(title)
    node = _topic_node(title, members, slug)
    if folder and isinstance(node, Target):
        # A topic whose placements name a folder has its pages there, one page too: the folder exists.
        node = module_page(title, [node], None)
        node.slug = folder
    if folder:
        node.named = True
    return node


def _topic_node(title: str, members: dict[str, list[Target]], slug: str) -> Container | Target:
    """topic_node, in the folder *slug*."""
    order = list(LIBRARIES)
    keys = sorted(members, key=lambda key: (order.index(key.split("/")[0]), key))
    if all(len(key.split("/")) == len(target.module) for key in keys for target in members[key]):
        # Modules follow the modules they use; declarations keep their source order.
        keys = [group.title for group in dependency_order([Container(key, key, members[key]) for key in keys])]
        items = [target for key in keys for target in members[key]]
        if len(items) == 1:
            return items[0]
        page = module_page(title, items, module_groups(items) if len(keys) == 1 else None)
        page.slug = slug
        return page
    children = dependency_order([page for key in keys for page in directory_pages(members[key], len(key.split("/")))])
    if len(children) == 1 and isinstance(children[0], Container):
        children[0].title, children[0].slug = title, slug
        return children[0]
    return chunk(title, slug, namesake_first(title, children), ranges=False)


def same_title(a: str, b: str) -> bool:
    return a.replace("–", "-").casefold() == b.replace("–", "-").casefold()


def module_pieces(page: Container) -> list:
    """A page's children; for a module page merged from several modules, a page per module, as a directory shows them."""
    if page.navigation != "module" or not all(isinstance(child, Target) for child in page.children):
        return page.children
    modules: dict[tuple[str, ...], list[Target]] = defaultdict(list)
    for target in page.children:
        modules[target.module].append(target)
    if len(modules) == 1:
        return page.children
    return [
        items[0] if len(items) == 1 else module_page(page_title(items[0].module_title) or topic_title(module[-1]), items, module_groups(items))
        for module, items in modules.items()
    ]


def namesake_first(title: str, children: list) -> list:
    """A child page titled like its parent is the parent's own material: its pages lead the parent's, if they fit on it."""
    own = [node for node in children if isinstance(node, Container) and same_title(node.title, title)]
    if not own:
        return children
    pieces = [piece for node in own for piece in module_pieces(node)]
    led = dependency_order(pieces + [node for node in children if all(node is not other for other in own)], lead=tuple(pieces))
    return namesake_first(title, led) if len(led) <= MAX_CHILDREN else children


def subject_tree(subject: str, targets: list[Target], taxonomy: dict) -> Container:
    """A subject's fields, subfields (at any depth) and topics, as the taxonomy places its modules."""
    entry = taxonomy["subjects"][subject]
    topics: dict[tuple[str, str], dict[str, list[Target]]] = defaultdict(lambda: defaultdict(list))
    for target in targets:
        placed = placement(target.module, taxonomy["placements"])
        if placed:
            key, spot = placed
            topics[(spot["to"], spot["title"])][key].append(target)
        else:
            key = "/".join(target.module)
            topics[(f"{subject}/{UNPLACED['slug']}", topic_title(target.module[-1]))][key].append(target)
    at: dict[str, list] = defaultdict(list)
    folders = topic_folders(taxonomy["placements"], taxonomy.get("subjects"))
    for (to, title), members in topics.items():
        at[to.split("/", 1)[1]].append(topic_node(title, members, folders.get((to, title))))

    def page(spec: dict, children: list) -> Container:
        node = chunk(spec["title"], spec["slug"], namesake_first(spec["title"], children), ranges=False)
        node.prose = spec["description"]
        return node

    def level(spec: dict, path: str) -> Container | None:
        """A field's or subfield's page, its subfields first, at any depth: None when nothing is placed in it."""
        # The taxonomy orders fields and subfields; topics follow the topics they use, then their titles.
        inner = [node for sub in spec.get("subfields", []) if (node := level(sub, f"{path}/{sub['slug']}"))]
        inner += dependency_order(sorted(at.pop(path, []), key=lambda node: node.title.casefold()))
        return page(spec, inner) if inner else None

    fields = [node for spec in [*entry["fields"], UNPLACED] if (node := level(spec, spec["slug"]))]
    if at:
        raise SystemExit(f"{TAXONOMY.relative_to(ROOT)}: {subject} places topics in unknown fields {sorted(at)}")
    return Container(entry["title"], subject, fields, prose=entry["description"])


def link_v2(targets: list[Target], dependencies: dict) -> None:
    """Add Lean dependency edges between v2 articles from sources/v2/lean-dependencies.json."""
    by_name = {target.lean: target for target in targets if target.lean}

    def find(name: str) -> Target | None:
        return by_name.get(name)

    for name, entry in dependencies.items():
        target = find(name)
        if target is None:
            continue
        seen = {id(other) for other in target.depends + target.proof_depends}
        for kind, bucket in (("statement", target.depends), ("proof", target.proof_depends)):
            for dependency in entry[kind]:
                other = find(dependency)
                if other is not None and other is not target and id(other) not in seen:
                    bucket.append(other)
                    seen.add(id(other))


def assign_paths(node: Container, directory: Path, kept: dict[str, Path] | None = None) -> None:
    """Paths for a page's children. Siblings that share a slug are numbered, but a
    declaration that stays in its folder keeps its file name (``kept``, by Lean
    name), so reordering siblings never hands its URL to another, a folder a
    placement names keeps its name (Container.named), and a folder whose
    declarations all have their pages in one folder of *directory* keeps that
    folder's name when its title, and so its slug, changes."""
    node.path = directory / "README.md"
    taken: set[str] = set(RESERVED_SLUGS)
    staying: set[int] = set()
    for child in node.children:
        before = (kept or {}).get(page_key(child)) if isinstance(child, Target) else None
        if before and before.parent == directory and before.stem not in taken and re.fullmatch(re.escape(child.slug) + r"(?:-\d+)?", before.stem):
            child.slug = before.stem
            taken.add(child.slug)
            staying.add(id(child))
    # A folder a placement names keeps its name (topic_folders): a sibling sharing it is numbered instead.
    for child in node.children:
        if isinstance(child, Container) and child.named and child.slug not in taken:
            taken.add(child.slug)
            staying.add(id(child))
    # A folder keeps the name it has, as a declaration keeps its file name, when its heading or title gives it
    # another slug: when every declaration below it that has a page now has it under one folder right in
    # *directory*. Not when a sibling's own slug is that name (that sibling keeps it), when another sibling's pages
    # are all there too (neither can tell it was that folder), nor for a pagination part, whose number follows the
    # layout.
    slugs = Counter(child.slug for child in node.children)
    homes: dict[int, str] = {}
    for child in node.children:
        if not isinstance(child, Container) or id(child) in staying or re.fullmatch(r"part-\d+", child.slug):
            continue
        found = {under(before, directory).parts[0] for target in walk(child) if isinstance(target, Target)
                 and (before := (kept or {}).get(page_key(target))) is not None and is_under(before, directory)
                 and len(under(before, directory).parts) > 1}
        if len(found) == 1:
            homes[id(child)] = next(iter(found))
    claimed = Counter(homes.values())
    for child in node.children:
        home = homes.get(id(child))
        if (home is not None and home != child.slug and claimed[home] == 1 and home not in taken and not slugs[home]
                and not re.fullmatch(r"part-\d+", home)):
            child.slug = home
            taken.add(home)
            staying.add(id(child))
    for child in node.children:
        if id(child) not in staying:
            base, number = child.slug, 1
            while child.slug in taken:
                number += 1
                child.slug = f"{base}-{number}"
            taken.add(child.slug)
        if isinstance(child, Container):
            assign_paths(child, directory / child.slug, kept)
        else:
            child.path = directory / f"{child.slug}.md"


def under(path: Path, folder: Path) -> Path:
    """`path.relative_to(folder)`, from their parts when *folder*'s begin *path*'s: pathlib's own compares *folder*
    with every parent of *path*, which it builds, and that took most of the time the wiki's pages took to render."""
    parts, prefix = path.parts, folder.parts
    if parts[: len(prefix)] == prefix:
        return type(path)(*parts[len(prefix) :])
    return path.relative_to(folder)


def is_under(path: Path, folder: Path) -> bool:
    """`path.is_relative_to(folder)`, from their parts when it is (see under)."""
    return path.parts[: len(folder.parts)] == folder.parts or path.is_relative_to(folder)


def rel(source: Path, target: Path) -> str:
    """Relative link from one vault file to another."""
    common = 0
    for left, right in zip(source.parent.parts, target.parts):
        if left != right:
            break
        common += 1
    up = len(source.parent.parts) - common
    return "/".join([".."] * up + list(target.parts[common:]))


def frontmatter(fields: list[tuple[str, str]], previous: str | None) -> str:
    match = ARTICLE_ID.search(previous or "")
    lines = ([f"article_id: {match.group(1)}"] if match else []) + [f"{key}: {value}" for key, value in fields]
    return "---\n" + "\n".join(lines) + "\n---\n\n" if lines else ""


def listed(children: list) -> list:
    """A page's children in the order its list shows them.

    Render turns a bullet that links one of the page's own articles into the
    article's card, so an article among the sub-pages would split their list:
    articles after the first sub-page follow the last one. A leading run of
    articles, an umbrella's or namesake's own, still leads.
    """
    first = next((index for index, child in enumerate(children) if isinstance(child, Container)), len(children))
    rest = children[first:]
    return children[:first] + [child for child in rest if isinstance(child, Container)] + [child for child in rest if isinstance(child, Target)]


def render_container(node: Container, previous: str | None, extra: str = "") -> str:
    vault_path = under(node.path, VAULT)
    lines = [f"# {title_heading(node.title, node.prose or '')}", ""]
    if node.prose:
        lines += [node.prose.replace("SOURCES/", rel(vault_path, Path("sources")) + "/"), ""]
    if extra:
        lines += [extra, ""]
    # Mathematical introductions and region labels are authored curation.
    # Regenerating the inventory must not erase them or infer them from paths.
    introduction = re.search(r"(?ms)^## Mathematical overview\n(.*?)(?=^## |\Z)", previous or "")
    if introduction:
        heading = re.search(r"(?m)^# (.+)$", previous or "")
        if heading:
            lines[0] = "# " + heading.group(1)
        text = introduction.group(1).strip()
        if text:
            lines += ["## Mathematical overview", "", text, ""]
        lines += ["## Contents", ""]
    level = "###" if introduction else "##"

    def link(child: Container | Target) -> str:
        return f"- [{link_text(child.title)}]({rel(vault_path, under(child.path, VAULT))})"

    if node.children and all(isinstance(child, Container) and child.navigation == "transparent" for child in node.children):
        # Pagination parts read as sections of this page, not as pages to open.
        # Each heading still links its part, which keeps the part, and so the
        # depth of its children, in the site navigation built from these links.
        for part in node.children:
            heading = f"[{link_text(part.title)}]({rel(vault_path, under(part.path, VAULT))})"
            lines += [f"{level} {heading}", "", *(link(child) for child in listed(part.children)), ""]
        lines.pop()
    elif node.groups:
        current = None
        for group, child in zip(node.groups, node.children):
            if group and group != current:
                if lines[-1] != "":
                    lines.append("")
                lines += [f"{level} {group}", ""]
            current = group or current
            lines.append(link(child))
    else:
        lines += [link(child) for child in listed(node.children)]
    fields = [("navigation", node.navigation)] if node.navigation else []
    header = (previous or "").split("---", 2)
    if len(header) == 3 and not header[0].strip():
        area = re.search(r"(?m)^area:\s*(.+)$", header[1])
        if area:
            fields.append(("area", area.group(1).strip()))
    return frontmatter(fields, previous) + "\n".join(lines) + "\n"


def render_target(target: Target, previous: str | None) -> str:
    vault_path = under(target.path, VAULT)
    fields = [("declaration", target.declaration)]
    citations = [resolve_citation(citation) for citation in target.citations]
    # Autoform reads a cited article as one that links its source; a citation in plain text claims no origin.
    if any(link_targets(citation) for citation in citations):
        fields.append(("origin", "cited"))
    if target.statement:
        fields.append(("statement", "formalized"))
    if target.proof:
        fields.append(("proof", "formalized"))
    if target.lean:
        fields.append(("lean", target.lean))
    shown = target.description if target.shown is None else target.shown
    # The heading goes in last: whether its brackets are escaped depends on the body (title_heading).
    lines = ["", "", shown, ""]
    if target.remarks:
        # What the source claims beyond the statement, as its docstring gives it (SOURCE_CLAIMS), with the opener.
        first, *rest = target.remarks
        lines += ["## Remarks", "", f"{REMARKS_OPENER} {first}", ""] + [line for remark in rest for line in (remark, "")]
    lines += ["## Depends on", ""]
    if target.depends:
        lines += [f"- [{link_text(o.title)}]({rel(vault_path, under(o.path, VAULT))})" for o in target.depends]
    else:
        lines.append("This node has no prerequisites.")
    if target.proof_depends:
        lines += ["", "## Proof depends on", ""]
        lines += [
            f"- [{link_text(o.title)}]({rel(vault_path, under(o.path, VAULT))})" for o in target.proof_depends
        ]
    if citations:
        lines += ["", "## Sources", ""] + [f"- {publishable(citation)}" for citation in citations]
    body = "\n".join(lines[1:])
    lines[0] = f"# {publishable(title_heading(target.title, body), heading=True)}"
    return frontmatter(fields, previous) + "\n".join(lines) + "\n"


def walk(node: Container):
    yield node
    for child in node.children:
        if isinstance(child, Container):
            yield from walk(child)
        else:
            yield child


def library_navigation_section(text: str) -> str:
    """Keep authored library links; refuse ambiguous headings rather than erase them."""
    parts = article_parts(text)
    if any(section.title != "Library navigation" for section in parts.sections):
        raise ValueError("Coverage authored sections belong under ## Library navigation, with lower-level headings")
    if len(parts.sections) > 1:
        raise ValueError("Coverage has more than one Library navigation section")

    def check_unparsed_heading(line: str) -> str:
        # A setext heading or one hidden by a comment stays in the preamble.
        if line.strip().lstrip("#").strip().casefold() == "library navigation":
            raise ValueError("Coverage must use a visible ## Library navigation heading")
        return line

    outside_fences(parts.statement, check_unparsed_heading)
    return f"## Library navigation\n\n{parts.sections[0].body}\n" if parts.sections else ""


def render_coverage(rows: list[tuple[str, str, str]], library_navigation: str = "") -> str:
    lines = [
        "---",
        "kind: coverage",
        "status: in-progress",
        "---",
        "",
        "# ATLAS coverage",
        "",
        "Each documented public declaration of the ATLAS v2 libraries, instances aside, gets one",
        "roadmap article, which `scripts/graph/sync_wiki.py declarations` writes from its docstring; a",
        "declaration the Lean index does not select waits for an editor. The counts below are of",
        "documented non-instance declarations, so they include any whose article that sync has",
        "yet to write. Progress percentages and target counts cover only the decomposed rows below;",
        "they are not repository-wide coverage.",
        "",
        "| Area | Coverage | Evidence |",
        "| --- | --- | --- |",
    ]
    lines += [f"| {area} | {coverage} | {evidence} |" for area, coverage, evidence in rows]
    if library_navigation:
        lines += ["", library_navigation.rstrip("\n")]
    return "\n".join(lines) + "\n"


def render_roadmap_root(taxonomy: dict, subjects: list[str], previous: str | None) -> str:
    lines = ["# The Graph of Mathematics"]
    for region, members in regions(taxonomy, subjects).items():
        lines += ["", f"## {region}", ""]
        lines += [f"- [{taxonomy['subjects'][subject]['title']}]({subject}/README.md)" for subject in members]
    # The same pages again, by the Lean library holding their declarations: code-library navigation, not an area.
    lines += ["", "## Lean libraries", "", "The same pages, by the Lean library that holds their declarations.", ""]
    for library, description in (
        ("Domains", "application-specific models."),
        ("CSLibExt", "computer-science developments."),
        ("PhyslibExt", "physics developments."),
    ):
        lines.append(f"- [{library}](../coverage/README.md#{library.lower()}): {description}")
    return frontmatter([], previous) + "\n".join(lines) + "\n"


def regions(taxonomy: dict, subjects: list[str]) -> dict[str, list[str]]:
    """Each region's subjects that hold articles, in the taxonomy's order."""
    out = {region: [subject for subject in members if subject in subjects] for region, members in taxonomy["regions"].items()}
    placed = {subject for members in out.values() for subject in members}
    if set(subjects) - placed:
        out["Other subjects"] = [subject for subject in subjects if subject not in placed]
    return {region: members for region, members in out.items() if members}


def page_entry(text: str, label: str | None = None) -> dict[str, str]:
    """What a regeneration keeps from a page: its article id, and its Lean name or, without one, its label from page_key."""
    header = text.split("---", 2)
    if len(header) != 3 or header[0].strip():
        return {}
    entry = {}
    article = ARTICLE_ID.search(header[1])
    if article:
        entry["article_id"] = article.group(1)
    lean = re.search(r"(?m)^lean: (\S+)$", header[1])
    if lean:
        entry["lean"] = lean.group(1)
    elif label:
        entry["label"] = label
    return entry


def render_page_map(files: dict[Path, str], labels: dict[Path, str] | None = None) -> str:
    """graph/pages.json: the entry of every generated page that has one, by its path in the roadmap, a line each.

    labels holds the page_key of each page without a Lean name, which the page itself does not show.
    """
    labels = labels or {}
    entries = {
        under(path, ROADMAP).as_posix(): page_entry(text, labels.get(path))
        for path, text in files.items()
        if is_under(path, ROADMAP)
    }
    lines = [f"{json.dumps(path, ensure_ascii=False)}: {json.dumps(entry, ensure_ascii=False, sort_keys=True)}"
             for path, entry in sorted(entries.items()) if entry]
    return "{\n" + ",\n".join(lines) + "\n}\n"


def committed_pages() -> dict[Path, dict[str, str]]:
    """Each page's entry in graph/pages.json, as the last regeneration left it."""
    if not PAGE_MAP.is_file():
        return {}
    return {ROADMAP / path: entry for path, entry in json.loads(PAGE_MAP.read_text()).items()}


def ids_by_lean() -> dict[str, str]:
    """Article ids by Lean name, so a page that moves keeps its id."""
    found: dict[str, set[str]] = defaultdict(set)
    for entry in committed_pages().values():
        if "article_id" in entry and "lean" in entry:
            found[entry["lean"]].add(entry["article_id"])
    return {name: next(iter(ids)) for name, ids in found.items() if len(ids) == 1}


def page_key(target: Target) -> str | None:
    """How regeneration finds a declaration's current page: its Lean name, or else its library, module and title."""
    if target.lean:
        return target.lean
    return f"{target.book}, {'.'.join(target.module)}\n{target.title}" if target.module else None


def pages_by_lean() -> dict[str, Path]:
    """The current page of each declaration, by page_key, so a declaration that stays in its folder keeps its file name."""
    found: dict[str, set[Path]] = defaultdict(set)
    for path, entry in committed_pages().items():
        key = entry.get("lean") or entry.get("label")
        if key:
            found[key].add(path)
    return {key: next(iter(paths)) for key, paths in found.items() if len(paths) == 1}


def generate(titles: dict | None = None, dependency_file: Path | None = None, rendered: list | None = None, index=None,
             unindexed: list | None = None) -> dict[Path, str]:
    """Every page, by path, with graph/pages.json; ``titles`` as load_library takes them, and the Lean
    dependency edges from ``dependency_file`` (default sources/v2/lean-dependencies.json) when it exists.
    Every article's Target is added to ``rendered`` when given, and each documented declaration the Lean index
    lacks, as `path:line name`, to ``unindexed``; ``index`` is the project's, when already built."""
    # autoform/'s Lean files are AutoformBot's test fixtures, not part of the wiki.
    index = index or index_project(ROOT, exclude_roots=("autoform",))
    files: dict[Path, str] = {}
    # A page keeps the article id it had at its path, which is all the renderers take from the page before.
    ids_at = {path: entry["article_id"] for path, entry in committed_pages().items() if "article_id" in entry}
    previous = lambda path: f"---\narticle_id: {ids_at[path]}\n---\n" if path in ids_at else None  # noqa: E731
    known_ids = ids_by_lean()
    kept = pages_by_lean()
    v2_coverage = []
    taxonomy = load_taxonomy()
    v2_loaded = {library: load_library(library, index, taxonomy, titles) for library in LIBRARIES}
    v2_by_subject: dict[str, list[Target]] = defaultdict(list)
    for targets, _ in v2_loaded.values():
        for target in targets:
            v2_by_subject[target.location].append(target)
    subjects = sorted(v2_by_subject)
    unplaced = sorted({"/".join(t.module) for ts in v2_by_subject.values() for t in ts if not placement(t.module, taxonomy["placements"])})
    if unplaced:
        print(f"note: {len(unplaced)} modules have no place in {TAXONOMY.relative_to(ROOT)} yet, so their subjects list them "
              f"as not yet classified: {', '.join(unplaced[:5])}{', ...' if len(unplaced) > 5 else ''}", file=sys.stderr)
    unsubjected = sorted(path for _, summary in v2_loaded.values() for path in summary["unsubjected"])
    if unsubjected:
        print(f"note: {len(unsubjected)} modules are in folders with no subject in {TAXONOMY.relative_to(ROOT)} or "
              f"generate_wiki.LIBRARIES, so they get no pages yet: {', '.join(unsubjected[:5])}"
              f"{', ...' if len(unsubjected) > 5 else ''}", file=sys.stderr)
    if unindexed is not None:
        unindexed.extend(sorted(entry for _, summary in v2_loaded.values() for entry in summary["unindexed"]))
    # Dependencies come first: they order the topics.
    dependency_file = dependency_file or SOURCES / "v2" / "lean-dependencies.json"
    dependency_data = None
    if dependency_file.is_file():
        dependency_data = json.loads(dependency_file.read_text())
        link_v2(
            [target for targets, _ in v2_loaded.values() for target in targets],
            dependency_data["articles"],
        )
    trees = []
    for subject in subjects:
        tree = subject_tree(subject, v2_by_subject[subject], taxonomy)
        assign_paths(tree, ROADMAP / subject, kept)
        trees.append(tree)
    every_v2 = Container("v2", "v2", trees)
    lean_counts = Counter(node.lean for node in walk(every_v2) if isinstance(node, Target) and node.lean)
    for node in walk(every_v2):
        if node is not every_v2:
            render = render_container if isinstance(node, Container) else render_target
            prior = previous(node.path)
            # A declaration keeps its id by Lean name, whatever page held its path before.
            if isinstance(node, Target) and lean_counts[node.lean] == 1 and node.lean in known_ids:
                prior = f"article_id: {known_ids[node.lean]}\n"
            files[node.path] = render(node, prior)
            if rendered is not None and render is render_target:
                rendered.append(node)
    for library, (_, summary) in v2_loaded.items():
        v2_coverage.append(
            (
                f"v2 / {library}",
                "DECOMPOSED",
                f"[{summary['documented']} documented public non-instance declarations](../roadmap/README.md) "
                f"across {len(summary['subjects'])} subjects; {summary['instances']} instances and "
                f"{summary['public'] - summary['instances'] - summary['documented']} undocumented public non-instance "
                "declarations are not articles.",
            )
        )
    coverage = v2_coverage + [
        ("v2 tests (MathlibExtTest, CSLibExtTest, PhyslibExtTest, DomainsTest)", "OUT", "Tests and diagnostics rather than mathematical results."),
    ]
    root = ROADMAP / "README.md"
    files[root] = render_roadmap_root(taxonomy, subjects, previous(root))
    # The map draws one region per area, with its subjects inside.
    atlas = {"schema": "autoform-atlas/v1", "areas": regions(taxonomy, subjects)}
    files[VAULT / "atlas.json"] = json.dumps(atlas, indent=2, ensure_ascii=False) + "\n"
    coverage_path = VAULT / "coverage" / "README.md"
    navigation = library_navigation_section(coverage_path.read_text(encoding="utf-8")) if coverage_path.is_file() else ""
    files[coverage_path] = render_coverage(coverage, navigation)
    labels = {node.path: page_key(node) for node in walk(every_v2) if isinstance(node, Target) and not node.lean}
    files[PAGE_MAP] = render_page_map(files, labels)
    return files
