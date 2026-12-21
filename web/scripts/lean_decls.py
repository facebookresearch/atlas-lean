#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.
"""Lean declarations from Lean source files, without Lean: names, kinds, statements, docstrings.

Part of the search index builder (build_search_index.py). It reads the files as text and follows
the parts of Lean's syntax that name things: namespaces, sections, declarations, attributes,
aliases, and the names `@[to_additive]` generates (with Mathlib's own name-guessing rules, ported
from Mathlib/Tactic/Translate/GuessName.lean and ToAdditive.lean). Private declarations, instances
and examples are left out.
"""

import os
import re
from collections.abc import Iterable, Iterator

# Lean identifiers: ASCII letters, Greek (except λ, Π, Σ), Coptic, letter-like symbols and
# mathematical script letters start them; digits, ', !, ? and subscripts may follow.
_START = (
    "A-Za-z_\u0391-\u039f\u03a1\u03a4-\u03a9\u03b1-\u03ba\u03bc-\u03c9\u03ca-\u03fb"
    "\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
)
_REST = _START + "0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
_COMPONENT = f"(?:«[^»\\n]*»|[{_START}][{_REST}]*)"
NAME = re.compile(f"{_COMPONENT}(?:\\.{_COMPONENT})*")

KINDS = {
    "theorem": "theorem",
    "lemma": "theorem",
    "def": "def",
    "abbrev": "abbrev",
    "irreducible_def": "def",
    "opaque": "def",
    "axiom": "axiom",
    "structure": "structure",
    "class": "class",
    "inductive": "inductive",
    "coinductive": "inductive",
    "alias": "alias",
    "proof_wanted": "wanted",
    "theorem_wanted": "wanted",
}
MODIFIERS = {
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "nonrec",
    "public",
    "meta",
    "scoped",
    "local",
}
OPENERS, CLOSERS = "([{⟨⦃", ")]}⟩⦄"
SIG_LIMIT = 400
DOC_LIMIT = 280


def scan(text: str) -> tuple[str, list[tuple[int, int, int, str]]]:
    """The text with comments, docstrings and string contents blanked (newlines kept), and the
    docstrings as (start line, start column, end line, text)."""
    out = list(text)
    docs = []
    i, n = 0, len(text)
    line = 0

    def blank(a: int, b: int) -> None:
        for k in range(a, b):
            if out[k] != "\n":
                out[k] = " "

    while i < n:
        c = text[i]
        if c == "\n":
            line += 1
            i += 1
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            blank(i + 1, min(j, n))
            line += text.count("\n", i, j)
            i = j + 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            blank(i, j)
            i = j
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if text.startswith("/--", i) and not text.startswith("/--/", i):
                col = i - (text.rfind("\n", 0, i) + 1)
                docs.append(
                    (line, col, line + text.count("\n", i, j), text[i + 3 : j - 2])
                )
            blank(i, j)
            line += text.count("\n", i, j)
            i = j
        else:
            i += 1
    return "".join(out), docs


def commands(
    clean: str, docs: list[tuple[int, int, int, str]]
) -> Iterator[tuple[int, str, str]]:
    """Top-level commands as (first line, text, docstring). A command starts at column 0; lines
    that only hold attributes or modifiers join the command below them."""
    lines = clean.split("\n")
    doc_end = {}
    for _start, col, end, body in docs:
        if col == 0:
            doc_end[end] = (col, body)
    start, buf, doc, pending = None, [], "", ""
    for k, text in enumerate(lines):
        if k in doc_end:
            pending = doc_end[k][1]
        begins = bool(text) and not text[0].isspace() and text[0] not in "|)]}⟩,·"
        if not begins and k in doc_end and doc_end[k][0] == 0 and text.strip():
            begins = True
        if begins and not (buf and _only_prefix(" ".join(buf))):
            if buf:
                yield start, "\n".join(buf), doc
            start, buf, doc = k, [], pending
            pending = ""
        if start is not None:
            buf.append(text)
    if buf:
        yield start, "\n".join(buf), doc


def _only_prefix(text: str) -> bool:
    """Whether the text holds nothing but attributes and modifiers (so the command goes on)."""
    i, n = 0, len(text)
    seen = False
    while True:
        while i < n and text[i].isspace():
            i += 1
        if i >= n:
            return seen
        if text.startswith("@[", i):
            j = _match_bracket(text, i + 1)
            if j >= n and not text.rstrip().endswith("]"):
                return True
            i, seen = j, True
            continue
        m = re.match(r"\w+", text[i:])
        if m and m.group(0) in MODIFIERS:
            i, seen = i + m.end(), True
            continue
        return False


def _match_bracket(text: str, i: int) -> int:
    """Index just past the bracket group that opens at text[i]."""
    depth = 0
    for j in range(i, len(text)):
        if text[j] in OPENERS:
            depth += 1
        elif text[j] in CLOSERS:
            depth -= 1
            if depth == 0:
                return j + 1
    return len(text)


def _split_top(text: str, sep: str = ",") -> list[str]:
    parts, depth, cur = [], 0, []
    for c in text:
        if c in OPENERS:
            depth += 1
        elif c in CLOSERS:
            depth -= 1
        if c == sep and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(c)
    parts.append("".join(cur))
    return [p.strip() for p in parts if p.strip()]


def _signature_end(text: str, i: int) -> int:
    """Where the statement that starts at text[i] ends: the first `:=`, `where` or `|` outside
    brackets."""
    depth = 0
    n = len(text)
    j = i
    while j < n:
        c = text[j]
        if c in OPENERS:
            depth += 1
        elif c in CLOSERS:
            depth -= 1
        elif depth <= 0:
            if text.startswith(":=", j):
                return j
            if (
                c == "|"
                and (j == 0 or text[j - 1].isspace())
                and not text.startswith("||", j)
            ):
                return j
            if (
                text.startswith("where", j)
                and (j == 0 or not text[j - 1].isalnum())
                and (j + 5 >= n or not (text[j + 5].isalnum() or text[j + 5] == "_"))
            ):
                return j
        j += 1
    return n


def squash(text: str, limit: int) -> str:
    text = " ".join(text.split())
    return text if len(text) <= limit else text[: limit - 1].rstrip() + "…"


class Scope:
    """The namespace stack, with sections and `mutual` blocks as unnamed entries."""

    def __init__(self) -> None:
        self.stack: list[list[str]] = []

    def namespace(self) -> list[str]:
        return [part for entry in self.stack for part in entry]

    def push(self, parts: list[str]) -> None:
        self.stack.append(parts)

    def pop(self) -> None:
        if self.stack:
            self.stack.pop()


def _components(name: str) -> list[str]:
    return [m.group(0) for m in re.finditer(_COMPONENT, name)]


def full_name(scope: Scope, name: str) -> str:
    parts = _components(name)
    if parts and parts[0] == "_root_":
        return ".".join(parts[1:])
    return ".".join(scope.namespace() + parts)


def parse_file(text: str) -> list[dict]:
    """The public declarations a Lean file makes, in file order. Each is a dict with name, kind,
    line (1-based), sig, doc, and when they apply: sorry (the body has `sorry`), dep (deprecated),
    add (the `@[to_additive]` config: {"target": name or None, "existing": bool})."""
    clean, docs = scan(text)
    scope = Scope()
    out = []
    for line, cmd, doc in commands(clean, docs):
        out.extend(_command(scope, line, cmd, doc))
    return out


def _prefix(cmd: str) -> tuple[int, list[str]]:
    """Where a command's keyword starts, after its attributes and modifiers, and the attributes
    (with "private" when the command is private)."""
    i, n = 0, len(cmd)
    attrs = []
    while True:
        while i < n and cmd[i].isspace():
            i += 1
        if cmd.startswith("@[", i):
            j = _match_bracket(cmd, i + 1)
            attrs.extend(_split_top(cmd[i + 2 : j - 1]))
            i = j
            continue
        m = re.match(r"(\w+)\b", cmd[i:])
        if not (m and m.group(1) in MODIFIERS):
            return i, attrs
        i += len(m.group(1))
        if m.group(1) == "private":
            attrs.append("private")


def _command(scope: Scope, line: int, cmd: str, doc: str) -> list[dict]:
    i, attrs = _prefix(cmd)
    m = re.match(r"([A-Za-z_]+)", cmd[i:])
    if not m:
        return []
    word = m.group(1)
    rest = cmd[i + len(word) :]
    if word == "namespace":
        name = NAME.search(rest)
        scope.push(_components(name.group(0)) if name else [])
        return []
    if word in ("section", "mutual"):
        scope.push([])
        return []
    if word == "end":
        scope.pop()
        return []
    if word == "attribute":
        return _attribute(scope, rest)
    if word == "class" and re.match(r"\s+inductive\b", rest):
        rest = re.sub(r"^\s+inductive", "", rest)
    if word not in KINDS or "private" in attrs:
        return []
    kind = KINDS[word]
    first = line + 1 + cmd[:i].count("\n")
    if kind == "alias":
        return _aliases(scope, rest, first, attrs, doc)
    m = re.match(r"\s*(" + NAME.pattern + ")", rest)
    if not m:
        return []
    name = full_name(scope, m.group(1))
    if not name:
        return []
    body_at = m.end()
    end = _signature_end(rest, body_at)
    decl = {
        "name": name,
        "kind": kind,
        "line": first,
        "sig": squash(rest[body_at:end], SIG_LIMIT),
    }
    if doc.strip():
        decl["doc"] = squash(doc, DOC_LIMIT)
    if re.search(r"\bsorry\b", rest[end:]):
        decl["sorry"] = True
    if any(a.startswith("deprecated") for a in attrs):
        decl["dep"] = True
    for a in attrs:
        cfg = _to_additive(a)
        if cfg is not None:
            decl["add"] = cfg
    return [decl]


def _attribute(scope: Scope, rest: str) -> list[dict]:
    """`attribute [to_additive] Foo`: the `@[to_additive]` config for a declaration made earlier,
    as a record of kind "attribute" with the names it may refer to."""
    m = re.match(r"\s*\[", rest)
    if not m:
        return []
    j = _match_bracket(rest, m.end() - 1)
    cfgs = [
        c for c in map(_to_additive, _split_top(rest[m.end() : j - 1])) if c is not None
    ]
    if not cfgs:
        return []
    out = []
    for raw in NAME.findall(rest[j:]):
        names = [full_name(scope, raw), ".".join(_components(raw))]
        out.append({"kind": "attribute", "names": names, "add": cfgs[-1]})
    return out


def _aliases(
    scope: Scope, rest: str, line: int, attrs: list[str], doc: str
) -> list[dict]:
    head = rest.split(":=", 1)[0].strip()
    after = rest.split(":=", 1)[1].split() if ":=" in rest else []
    target = after[0] if after else ""
    names = []
    if head.startswith("⟨"):
        names = [p for p in _split_top(head.strip("⟨⟩")) if p != "_"]
    else:
        m = NAME.match(head)
        names = [m.group(0)] if m else []
    out = []
    for raw in names:
        if not NAME.fullmatch(raw):
            continue
        decl = {
            "name": full_name(scope, raw),
            "kind": "alias",
            "line": line,
            "sig": f"alias of {target}",
        }
        if doc.strip():
            decl["doc"] = squash(doc, DOC_LIMIT)
        if any(a.startswith("deprecated") for a in attrs):
            decl["dep"] = True
        out.append(decl)
    return out


def _to_additive(attr: str) -> dict | None:
    m = re.match(r"(?:\w+\s+)?to_additive\b(.*)$", attr, re.S)
    if not m:
        return None
    rest = m.group(1)
    # Drop the options in parentheses and the docstring.
    rest = re.sub(r'"[^"]*"', " ", rest)
    out, depth = [], 0
    for c in rest:
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        elif depth == 0:
            out.append(c)
    words = "".join(out).split()
    if "self" in words or "none" in words:
        return None
    existing = "existing" in words
    names = [w for w in words if w != "existing" and NAME.fullmatch(w)]
    return {"target": names[0] if names else None, "existing": existing}


# Mathlib's guessName (Mathlib/Tactic/Translate/GuessName.lean) with to_additive's dictionaries
# (Mathlib/Tactic/Translate/ToAdditive.lean), Mathlib v4.36.0.
END_CAPITAL = {
    "LE": [""],
    "LT": [""],
    "GE": [""],
    "GT": [""],
    "WF": [""],
    "Coe": ["TC", "T", "HTCT"],
}
NAME_DICT = {
    "one": ["Zero"],
    "mul": ["Add"],
    "smul": ["VAdd"],
    "inv": ["Neg"],
    "div": ["Sub"],
    "sdiv": ["VSub"],
    "prod": ["Sum"],
    "hmul": ["HAdd"],
    "hsmul": ["HVAdd"],
    "hdiv": ["HSub"],
    "hpow": ["HSMul"],
    "finprod": ["Finsum"],
    "tprod": ["TSum"],
    "pow": ["NSMul"],
    "npow": ["NSMul"],
    "zpow": ["ZSMul"],
    "mabs": ["Abs"],
    "monoid": ["Add", "Monoid"],
    "submonoid": ["Add", "Submonoid"],
    "group": ["Add", "Group"],
    "subgroup": ["Add", "Subgroup"],
    "semigroup": ["Add", "Semigroup"],
    "torsor": ["Add", "Torsor"],
    "magma": ["Add", "Magma"],
    "haar": ["Add", "Haar"],
    "prehaar": ["Add", "Prehaar"],
    "unit": ["Add", "Unit"],
    "units": ["Add", "Units"],
    "cyclic": ["Add", "Cyclic"],
    "semigrp": ["Add", "Semigrp"],
    "grp": ["Add", "Grp"],
    "commute": ["Add", "Commute"],
    "semiconj": ["Add", "Semiconj"],
    "conjugates": ["Add", "Conjugates"],
    "conj": ["Add", "Conj"],
    "commutator": ["Add", "Commutator"],
    "rootable": ["Divisible"],
    "zpowers": ["ZMultiples"],
    "powers": ["Multiples"],
    "multipliable": ["Summable"],
    "gpfree": ["APFree"],
    "quantale": ["Add", "Quantale"],
    "square": ["Even"],
    "mconv": ["Conv"],
    "irreducible": ["Add", "Irreducible"],
    "mlconvolution": ["LConvolution"],
}
ABBREVIATIONS = {
    "isCancelAdd": "IsCancelAdd",
    "isLeftCancelAdd": "IsLeftCancelAdd",
    "isRightCancelAdd": "IsRightCancelAdd",
    "cancelAdd": "AddCancel",
    "leftCancelAdd": "AddLeftCancel",
    "rightCancelAdd": "AddRightCancel",
    "cancelCommAdd": "AddCancelComm",
    "commAdd": "AddComm",
    "zero_le": "Nonneg",
    "zeroLE": "Nonneg",
    "zero_lt": "Pos",
    "zeroLT": "Pos",
    "lezero": "Nonpos",
    "le_zero": "Nonpos",
    "ltzero": "Neg",
    "lt_zero": "Neg",
    "addAntidiagonal": "Antidiagonal",
    "addSingle": "Single",
    "addSupport": "Support",
    "addTSupport": "TSupport",
    "addPointed": "Pointed",
    "addSpanning": "Spanning",
    "addIndicator": "Indicator",
    "isEven": "Even",
    "isRegular": "IsAddRegular",
    "isLeftRegular": "IsAddLeftRegular",
    "isRightRegular": "IsAddRightRegular",
    "hasUniqueRoots": "hasUniqueDiv",
    "hasFundamentalDomain": "HasAddFundamentalDomain",
    "quotientMeasure": "AddQuotientMeasure",
    "negFun": "InvFun",
    "uniqueProds": "UniqueSums",
    "orderOf": "AddOrderOf",
    "zeroLePart": "PosPart",
    "leZeroPart": "NegPart",
    "isScalarTower": "VAddAssocClass",
    "isOfFinOrder": "IsOfFinAddOrder",
    "isCentralScalar": "IsCentralVAdd",
    "function_addSemiconj": "Function_semiconj",
    "function_addCommute": "Function_commute",
    "divisionAddMonoid": "SubtractionMonoid",
    "subNegZeroAddMonoid": "SubNegZeroMonoid",
    "modularCharacter": "AddModularCharacter",
    "addShift": "Shift",
    "addSubshift": "Subshift",
    "isQuotientCoveringMap": "IsAddQuotientCoveringMap",
    "addExact": "Exact",
    "isMonHom": "IsAddMonHom",
    "isPGroup": "IsAddPGroup",
    "mapMon": "MapAddMon",
    "monObj": "AddMonObj",
    "isModHom": "IsAddModHom",
    "mapMod": "MapAddMod",
    "modObj": "AddModObj",
    "yonedaMon": "YonedaAddMon",
    "conGen": "AddConGen",
    "unoneD": "unzeroD",
    "unone": "unzero",
}


def _upper(c: str) -> bool:
    return "A" <= c <= "Z"


def split_case(s: str) -> list[str]:
    out = []
    i0 = 0
    while True:
        i1 = i0 + 1
        if i1 >= len(s):
            out.append(s)
            return out
        c0, c1 = s[i0], s[i1]
        if c0 == "_" or c1 == "_":
            out.append(s[:i1])
            s, i0 = s[i1:], 0
            continue
        if _upper(c1):
            suffixes = END_CAPITAL.get(s[:i1])
            found = next((x for x in suffixes or [] if s[i1:].startswith(x)), None)
            if found is not None:
                out.append(s[:i1] + found)
                s, i0 = s[i1 + len(found) :], 0
                continue
            if not _upper(c0):
                out.append(s[:i1])
                s, i0 = s[i1:], 0
                continue
        i0 = i1


def _decapitalize_seq(s: str) -> str:
    k = 0
    while k < len(s) and _upper(s[k]):
        k += 1
    return s[:k].lower() + s[k:]


def _decapitalize_like(r: str, s: str) -> str:
    return s if (not r or _upper(r[0])) else _decapitalize_seq(s)


def _apply_dict(parts: list[str]) -> list[str]:
    out = []
    for x in parts:
        y = NAME_DICT.get(x.lower())
        if y is None:
            out.append(x)
        else:
            out.extend([_decapitalize_like(x, y[0]), *y[1:]])
    return out


def _fix_abbreviation(parts: list[str]) -> str:
    out, rest, acc = [], list(parts), []
    while rest or acc:
        if not rest:
            out.append(acc[0])
            rest, acc = acc[1:], []
            continue
        pre, rest = rest[0], rest[1:]
        acc = acc + [pre]
        t = "".join(acc)
        if pre == "_" and _upper(t[0]):
            out.append(acc[0])
            rest, acc = acc[1:] + rest, []
            continue
        post = ABBREVIATIONS.get(_decapitalize_seq(t))
        if post is not None:
            out.append(_decapitalize_like(t, post))
            acc = []
    return "".join(out)


def guess_name(s: str) -> str:
    return "'".join(
        _fix_abbreviation(_apply_dict(split_case(tok))) for tok in s.split("'")
    )


def _map_prefix(parts: list[str], translations: dict[str, str]) -> list[str]:
    for k in range(len(parts), 0, -1):
        hit = translations.get(".".join(parts[:k]))
        if hit is not None:
            return hit.split(".") + parts[k:]
    return parts


def additive_names(decls: list[dict], extra: dict[str, str]) -> list[dict]:
    """The declarations `@[to_additive]` makes from `decls`: same file, line and docstring, with
    `via` naming the declaration they come from. `extra` holds the file-level
    `insert_to_additive_translation` pairs."""
    translations = dict(extra)
    by_name = {d["name"]: d for d in decls if d["kind"] != "attribute"}
    for rec in decls:
        if rec["kind"] == "attribute":
            hit = next((by_name[n] for n in rec["names"] if n in by_name), None)
            if hit is not None and not hit.get("add"):
                hit["add"] = rec["add"]
    tagged = sorted(
        (d for d in by_name.values() if d.get("add")),
        key=lambda d: d["name"].count("."),
    )
    out = []
    for d in tagged:
        parts = d["name"].split(".")
        namespace = _map_prefix(parts[:-1], translations)
        target = d["add"]["target"]
        if target is None:
            name = ".".join(namespace + [guess_name(parts[-1])])
        elif target.startswith("_root_."):
            name = target[len("_root_.") :]
        else:
            k = len(target.split(".")) - 1
            name = ".".join(
                (namespace[: len(namespace) - k] if k else namespace) + [target]
            )
        if name == d["name"]:
            continue
        translations[d["name"]] = name
        if d["add"]["existing"]:
            continue
        new = {k: v for k, v in d.items() if k not in ("add", "sig")}
        new.update(name=name, via=d["name"], sig=d.get("sig", ""))
        out.append(new)
    return out


def translation_hints(text: str) -> dict[str, str]:
    return dict(
        re.findall(r"^insert_to_additive_translation\s+(\S+)\s+(\S+)", text, re.M)
    )


def read_files(root: str, rels: Iterable[str]) -> Iterator[tuple[str, str]]:
    for rel in rels:
        path = os.path.join(root, rel)
        with open(path, encoding="utf-8") as f:
            yield rel, f.read()
