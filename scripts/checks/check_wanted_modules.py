#!/usr/bin/env python3
"""Report a WantedExt module that declares nothing or that no wanted statement needs, and a wanted
theorem that is already proved.

When a module's last wanted statement is proved, its results move to a proved library and the
module is deleted (library/WantedExt/README.md). A module left behind that only imports other modules,
perhaps with `export`, `open` or local notation, declares nothing here; an `alias` counts as a
declaration. A module with no wanted statement must be imported by a module that holds one,
directly or through other WantedExt modules; otherwise no wanted statement needs it, and what it
holds belongs in a proved library.

A `theorem_wanted` whose full name is also the full name of a `theorem` or `lemma` in a library
outside WantedExt (any other `lean_lib` of lakefile.toml) is proved under that name, so the wanted
statement goes. Full names follow the enclosing `namespace` blocks and a leading `_root_.`. A
`private` theorem has a module-private name and does not count; a `protected` one does. A
`private theorem_wanted` counts like any other. Names that `alias`, `instance` or an attribute
such as `@[to_additive]` make are not matched.

Comments (nested block comments and docstrings included), string literals (raw, interpolated and
multi-line ones included) and char literals are blanked out before anything is matched; `«…»`
names are kept. A file that is not UTF-8, or has an unterminated comment or literal, is reported
as unreadable.

While FAIL_CLOSED is False the check lists what it finds and exits 0; set it to True to make its
findings, and unreadable files, fail it."""
from __future__ import annotations

import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LIBRARY = "WantedExt"
# Findings are listed without failing for now: queued pull requests may still leave wanted modules
# empty. Set to True to fail on them.
FAIL_CLOSED = False
ATTRIBUTES = r"(?:@\[(?:[^\[\]]|\[[^\[\]]*\])*\][ \t]*)*"
MODIFIER = r"(?:(?:private|protected|public|noncomputable|partial|nonrec|unsafe|scoped|local|meta)[ \t]+)"
# `open … in`, `omit … in` and the like may precede a declaration on its own line.
PREFIX = r"(?:(?:open|set_option|omit|include|variable)\b[^\n]*?\bin[ \t]+)*"
DECLARATION = re.compile(
    r"^[ \t]*" + PREFIX + ATTRIBUTES + r"(?P<modifiers>" + MODIFIER + r"*)"
    r"(?:theorem|lemma|def|abbrev|alias|instance|structure|class|inductive|coinductive|axiom|opaque|example"
    r"|irreducible_def|theorem_wanted|proof_wanted|def_wanted|instance_wanted|notation|infix|infixl"
    r"|infixr|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|declare_syntax_cat|initialize)\b",
    re.M)
SCOPE = re.compile(
    r"^[ \t]*" + ATTRIBUTES + r"(?:(?:public|private|noncomputable|meta)[ \t]+)*"
    r"(?P<kind>namespace|section|mutual|end)\b[ \t]*(?P<name>[^\s]*)", re.M)
NAME = r"(?:«[^»\n]*»|[^\s(){}\[\]⦃⦄:«])+"
THEOREM = re.compile(
    r"^[ \t]*" + PREFIX + ATTRIBUTES + r"(?P<modifiers>" + MODIFIER + r"*)"
    r"(?P<kind>theorem_wanted|theorem|lemma)\s+(?P<name>" + NAME + r")", re.M)
WANTED = re.compile(
    r"^[ \t]*" + PREFIX + ATTRIBUTES + MODIFIER + r"*(?:theorem_wanted|proof_wanted|def_wanted|instance_wanted)\b",
    re.M)
IMPORT = re.compile(r"\bimport\s+(?:all\s+)?([\w.'«»!?]+(?:[ \t]+[\w.'«»!?]+)*)")
CANDIDATE = re.compile(r"\b(?:theorem|lemma)\s+(" + NAME + r")")
TOKEN = re.compile(r'/-|--|«|r#*"|"|\'|[{}]')
CHAR = re.compile(r"'(?:\\(?:u\{[0-9A-Fa-f]+\}|x[0-9A-Fa-f]{2}|.)|[^\\'\n])'")
NAME_TAIL = re.compile(r"[\w'!?.₀-₉ₐ-ₜᵢ-ᵪ]")
NOT_NEWLINE = re.compile(r"[^\n]")
BLOCK = re.compile(r"/-|-/")


def blank(text: str) -> str:
    return NOT_NEWLINE.sub(" ", text)


def line_of(text: str, index: int) -> int:
    return text.count("\n", 0, index) + 1


def scan(text: str, i: int, out: list[str] | None, in_term: bool = False) -> int:
    """Copy the code of *text* from *i* to *out* with comments and literals blanked. With *in_term*,
    stop after the `}` that closes an interpolated string's term and return the index after it."""
    depth, start = 0, i
    while True:
        match = TOKEN.search(text, i)
        if match is None:
            if in_term:
                raise ValueError(f"unterminated interpolated term at line {line_of(text, start)}")
            if out is not None:
                out.append(text[i:])
            return len(text)
        k, token = match.start(), match.group()
        if out is not None:
            out.append(text[i:k])
        after_name = k > 0 and NAME_TAIL.match(text[k - 1]) is not None
        if token == "/-":
            nest, j = 1, k + 2
            while nest:
                nxt = BLOCK.search(text, j)
                if nxt is None:
                    raise ValueError(f"unterminated block comment at line {line_of(text, k)}")
                nest, j = nest + (1 if nxt.group() == "/-" else -1), nxt.end()
        elif token == "--":
            j = text.find("\n", k)
            j = len(text) if j < 0 else j
        elif token == "«":
            j = text.find("»", k + 1)
            if j < 0 or "\n" in text[k:j]:
                raise ValueError(f"unterminated «…» name at line {line_of(text, k)}")
            if out is not None:
                out.append(text[k:j + 1])
            i = j + 1
            continue
        elif token.startswith("r"):
            if after_name:
                if out is not None:
                    out.append("r")
                i = k + 1
                continue
            close = '"' + token[1:-1]
            j = text.find(close, match.end())
            if j < 0:
                raise ValueError(f"unterminated raw string at line {line_of(text, k)}")
            j += len(close)
        elif token == '"':
            interpolated = k > 1 and text[k - 1] == "!" and NAME_TAIL.match(text[k - 2]) is not None
            j = k + 1
            while True:
                if j >= len(text):
                    raise ValueError(f"unterminated string literal at line {line_of(text, k)}")
                if text[j] == "\\":
                    j += 2
                elif text[j] == '"':
                    j += 1
                    break
                elif interpolated and text[j] == "{":
                    j = scan(text, j + 1, None, in_term=True)
                else:
                    j += 1
        elif token == "'" and not after_name and (char := CHAR.match(text, k)):
            j = char.end()
        elif token == "{" and in_term:
            depth += 1
            j = k + 1
            if out is not None:
                out.append(token)
            i = j
            continue
        elif token == "}" and in_term:
            if depth == 0:
                return k + 1
            depth -= 1
            i = k + 1
            continue
        else:
            if out is not None:
                out.append(token)
            i = k + len(token)
            continue
        if out is not None:
            out.append(blank(text[k:j]))
        i = j


def code(text: str) -> str:
    """*text* with its comments and literals blanked out and its line breaks kept."""
    out: list[str] = []
    scan(text, 0, out)
    return "".join(out)


def declares_something(source: str) -> bool:
    return any("local" not in match["modifiers"].split() for match in DECLARATION.finditer(source))


def unneeded(sources: dict[str, str]) -> list[str]:
    """The modules of *sources* (module name to code) with no wanted statement that no module holding
    one imports, directly or through other modules of *sources*."""
    imports = {module: {name.replace("«", "").replace("»", "") for names in IMPORT.findall(text)
                        for name in names.split()}
               for module, text in sources.items()}
    needed = {module for module, text in sources.items() if WANTED.search(text)}
    pending = list(needed)
    while pending:
        for imported in imports[pending.pop()] & sources.keys() - needed:
            needed.add(imported)
            pending.append(imported)
    return sorted(sources.keys() - needed)


def theorems(source: str) -> list[tuple[str, str, set[str], int]]:
    """The kind, full name, modifiers and line of each `theorem_wanted`, `theorem` and `lemma` in
    *source*, the output of `code`."""
    events = sorted([*SCOPE.finditer(source), *THEOREM.finditer(source)], key=lambda match: match.start())
    scopes: list[tuple[str, str]] = []
    found, line, seen = [], 1, 0
    for match in events:
        line, seen = line + source.count("\n", seen, match.start()), match.start()
        kind = match["kind"]
        if kind == "namespace":
            scopes.extend(("namespace", part) for part in match["name"].split("."))
        elif kind in ("section", "mutual"):
            scopes.append((kind, match["name"]))
        elif kind == "end":
            if scopes and scopes[-1][0] != "namespace":
                scopes.pop()
            else:
                for _ in match["name"].split(".") if match["name"] else [""]:
                    if scopes and scopes[-1][0] == "namespace":
                        scopes.pop()
        else:
            name = match["name"].replace("«", "").replace("»", "")
            if name.startswith("_root_."):
                full = name.removeprefix("_root_.")
            else:
                full = ".".join([part for scope, part in scopes if scope == "namespace"] + [name])
            found.append((kind, full, set(match["modifiers"].split()), line))
    return found


def main() -> int:
    status, unreadable = 0, []
    label = "FAIL" if FAIL_CLOSED else "REPORT"

    def read(path: Path) -> str | None:
        try:
            return path.read_text(encoding="utf-8")
        except UnicodeDecodeError as error:
            reason = f"not UTF-8 ({error.reason} at byte {error.start})"
        except OSError as error:
            reason = f"cannot be read ({error.strerror or error})"
        unreadable.append(f"  {path.relative_to(ROOT).as_posix()}: {reason}")
        return None

    def source(path: Path, raw: str | None) -> str | None:
        if raw is None:
            return None
        try:
            return code(raw)
        except ValueError as error:
            unreadable.append(f"  {path.relative_to(ROOT).as_posix()}: {error}")
            return None

    # Each library's modules are in its folder, lakefile.toml's srcDir followed by its name (library/WantedExt).
    lakefile = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    folders = {lib["name"]: ROOT / str(lib.get("srcDir", ".")) / lib["name"] for lib in lakefile.get("lean_lib", [])}
    wanted_root = folders.get(LIBRARY, ROOT / "library" / LIBRARY)
    wanted_paths = sorted(wanted_root.rglob("*.lean")) if wanted_root.is_dir() else []
    sources = {path: source(path, read(path)) for path in wanted_paths}
    empty = [path.relative_to(ROOT).as_posix() for path, text in sources.items()
             if text is not None and not declares_something(text)]
    if empty:
        print(f"{label} [wanted modules]: {len(empty)} {LIBRARY} module(s) declare nothing. Delete each one and "
              "import what it imports where it was imported (library/WantedExt/README.md):", file=sys.stderr)
        for path in empty:
            print(f"  {path}", file=sys.stderr)
        status = 1
    readable = {path: text for path, text in sources.items() if text is not None}
    # A module's name is its path below its library's srcDir (library/), as Lake names it.
    module = {path: path.relative_to(wanted_root.parent).with_suffix("").as_posix().replace("/", ".")
              for path in readable}
    unused = set(unneeded({module[path]: text for path, text in readable.items()}))
    orphans = [path.relative_to(ROOT).as_posix() for path in readable
               if module[path] in unused and path.relative_to(ROOT).as_posix() not in empty]
    if orphans:
        print(f"{label} [wanted modules]: {len(orphans)} {LIBRARY} module(s) hold no wanted statement and no "
              "wanted statement needs them: no module holding one imports them, directly or through other "
              f"{LIBRARY} modules. Move each one to the matching proved library (library/WantedExt/README.md):",
              file=sys.stderr)
        for path in orphans:
            print(f"  {path}", file=sys.stderr)
        status = 1

    wanted: dict[str, list[str]] = {}
    for path, text in sources.items():
        for kind, full, _, line in theorems(text) if text and "theorem_wanted" in text else []:
            if kind == "theorem_wanted":
                wanted.setdefault(full, []).append(f"{path.relative_to(ROOT).as_posix()}:{line}")
    last = {full.rsplit(".", 1)[-1] for full in wanted}
    proved: dict[str, list[str]] = {}
    for library, folder in folders.items():
        if library == LIBRARY:
            continue
        for path in sorted(folder.rglob("*.lean")) if folder.is_dir() else []:
            raw = read(path)
            # Only a file that names a theorem after a wanted one is read in full.
            if raw is None or not last & {name.replace("«", "").replace("»", "").rsplit(".", 1)[-1]
                           for name in CANDIDATE.findall(raw)}:
                continue
            text = source(path, raw)
            for kind, full, modifiers, line in theorems(text) if text else []:
                if kind != "theorem_wanted" and "private" not in modifiers and full in wanted:
                    proved.setdefault(full, []).append(f"{path.relative_to(ROOT).as_posix()}:{line}")
    if proved:
        print(f"{label} [wanted modules]: {len(proved)} theorem_wanted statement(s) of {LIBRARY} are proved under "
              f"the same full name outside {LIBRARY}. Retire each wanted statement (library/WantedExt/README.md):",
              file=sys.stderr)
        for full in sorted(proved):
            print(f"  {full}: wanted at {', '.join(wanted[full])}; proved at {', '.join(proved[full])}",
                  file=sys.stderr)
        status = 1
    if unreadable:
        print(f"{label} [wanted modules]: {len(unreadable)} Lean file(s) could not be read (not UTF-8, or an "
              "unterminated comment or literal):", file=sys.stderr)
        for entry in unreadable:
            print(entry, file=sys.stderr)
        status = 1
    if not status:
        print(f"ok [wanted modules]: every {LIBRARY} module declares something, a wanted statement needs "
              f"each one, and no theorem_wanted is proved under its full name outside {LIBRARY}.")
        return 0
    if not FAIL_CLOSED:
        print(f"report-only [wanted modules]: {len(empty) + len(orphans) + len(proved)} finding(s) and "
              f"{len(unreadable)} unreadable file(s), listed above, do not fail the check yet (FAIL_CLOSED is False).")
        return 0
    return status


if __name__ == "__main__":
    sys.exit(main())
