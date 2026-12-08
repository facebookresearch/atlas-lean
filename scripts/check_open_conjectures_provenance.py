#!/usr/bin/env python3
"""Check provenance/open-conjectures.json against the OpenConjectures sources (fails closed).

    scripts/check_open_conjectures_provenance.py               check (check.sh preflight); exit 1 on failure
    scripts/check_open_conjectures_provenance.py --root DIR    check another checkout (used by the tests)
    scripts/check_open_conjectures_provenance.py --compiled    also check the compiled inventory (check.sh build)
    scripts/check_open_conjectures_provenance.py --emit-lean F write that Lean inventory check to F without running it

Every Lean file under OpenConjectures/ must have exactly one record, and every record must name an
existing file. A record pins the imported bytes, the immutable public upstream code they were copied
from (repository, commit, path, file hash, license file and the notice kept in the imported file),
and a fresh source review of its definitions and any conjectures it states. Historical status or adequacy labels
carried over from a source are informational: they never count as a source review. The manifest is
public, so it holds only public references; unknown fields are rejected.

The record's statements must be exactly the closed propositions its module defines: the definitions
(`def`, `abbrev`, `opaque`) whose type is `Prop`. Preflight reads them lexically with the repository's
source scanner (scripts/source_diagnostics.py), which sees only an explicit `: Prop` signature, and the
namespaces they sit in from its command recognizer. `--compiled` is the authority: after the build it
imports every recorded module and compares, module by module, the constants Lean compiled into it
whose kind is a definition and whose type is `Prop` (universe parameters allowed) with the record's
statements. It rejects closed inductive propositions regardless of the recorded names; preflight
rejects their explicit forms. Inferred `def p := True`, a parenthesized `(Prop)`, a wrong namespace
or another module's name cannot escape the compiled comparison.
"""
import argparse
import hashlib
import json
import os
import posixpath
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_public_references  # noqa: E402
from audit_compiled_modules import OPEN_CONJECTURES_INVENTORY_DONE, open_conjectures_inventory  # noqa: E402
import source_diagnostics  # noqa: E402

MANIFEST = "provenance/open-conjectures.json"
LIBRARY = "OpenConjectures"
LICENSE_DIR = "OpenConjectures/LICENSES/"
SCHEMA = "open-conjectures-provenance/v1"
ALLOWED_LICENSES = {"Apache-2.0", "MIT"}
ALLOWED_IMPORT_ROOTS = ("Mathlib", "Batteries", "MathlibExt", "CSLibExt", "PhyslibExt", "Domains", "OpenConjectures")
TOP_KEYS = {"schema", "library", "entries"}
ENTRY_KEYS = {"path", "imported_sha256", "statements", "upstream_code", "source_review", "historical_labels"}
UPSTREAM_KEYS = {"repo", "revision", "path", "url", "sha256", "license", "license_file", "license_file_sha256", "notice"}
REVIEW_KEYS = {"status", "statements", "sources", "comparison"}
SOURCE_KEYS = {"citation", "url"}
HISTORICAL_KEYS = {"source_status", "source_adequacy"}
PROPOSITION_KINDS = {"def", "abbrev"}
HEX64 = re.compile(r"[0-9a-f]{64}")
HEX40 = re.compile(r"[0-9a-f]{40}")
REPO = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*/[A-Za-z0-9][A-Za-z0-9_.-]*")
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|theorem_wanted|def_wanted|proof_wanted|native_decide|implemented_by|extern)\b")


class Failure(Exception):
    pass


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def normalized(path, prefix):
    return (isinstance(path, str) and path.startswith(prefix) and "\\" not in path and "//" not in path
            and posixpath.normpath(path) == path and not path.startswith("/") and ".." not in path.split("/")
            and all(part and not part.startswith(".") for part in path.split("/")))


def keys(obj, allowed, where, required=None):
    if not isinstance(obj, dict):
        raise Failure(f"{where}: expected an object")
    extra = sorted(set(obj) - allowed)
    if extra:
        raise Failure(f"{where}: unknown fields {extra}")
    missing = sorted((allowed if required is None else required) - set(obj))
    if missing:
        raise Failure(f"{where}: missing fields {missing}")


def nonempty_str(value, where):
    if not isinstance(value, str) or not value.strip():
        raise Failure(f"{where}: expected a nonempty string")


def https_url(value, where):
    nonempty_str(value, where)
    if not value.startswith("https://") or any(c.isspace() for c in value):
        raise Failure(f"{where}: expected an https URL")


def components(name):
    return source_diagnostics.COMPONENT_RE.findall(name)


def namespaces_by_line(code):
    """Line -> namespace components in force there, from the scanner's namespace/section/end commands.

    As in Lean, `namespace A.B` opens one scope per component and `end` closes as many as it names; a
    `section` opens a scope that adds no name. An `end` that does not close the innermost scopes fails."""
    scopes, states = [], {}  # each open scope: (component or None, whether it is a namespace)
    for command in source_diagnostics.COMMAND.finditer(code):
        kind = command.group("kind")
        line = code.count("\n", 0, command.start()) + 1
        states[line] = tuple(name for name, is_namespace in scopes if is_namespace)
        if kind not in ("namespace", "section", "end"):
            continue
        rest = code[command.end():].split("\n", 1)[0].strip()
        if rest and source_diagnostics.NAME.fullmatch(rest) is None:
            raise Failure(f"unsupported {kind} name {rest!r}")
        parts = components(rest) if rest else []
        if kind == "namespace":
            if not parts:
                raise Failure("namespace without a name")
            scopes.extend((part, True) for part in parts)
        elif kind == "section":
            scopes.extend([(part, False) for part in parts] or [(None, False)])
        else:
            closing = parts or [None]
            if len(scopes) < len(closing) or [name for name, _ in scopes[len(scopes) - len(closing):]] != closing:
                raise Failure(f"`end{' ' + rest if rest else ''}` does not close the innermost scope")
            del scopes[len(scopes) - len(closing):]
    # Lean closes the scopes still open at the end of a file (a module's `public section`, for example).
    return states


def closed_propositions(path, code):
    """Fully qualified names of the closed propositions the file defines (`def`/`abbrev` with signature `: Prop`)."""
    states = namespaces_by_line(code)
    found = []
    for decl in source_diagnostics.declarations(path):
        if decl.kind in {"inductive", "structure", "class"} and decl.signature.strip() == ": Prop":
            raise Failure(f"{path.name}: closed {decl.kind} proposition {decl.name} must use a reviewed def : Prop")
        if decl.kind not in PROPOSITION_KINDS or decl.signature.strip() != ": Prop":
            continue
        written = components(decl.name)
        if written and written[0] == "_root_":
            full = written[1:]
        else:
            full = list(states.get(decl.line, ())) + written
        found.append(".".join(full))
    return found


def library_sources(root):
    base = root / LIBRARY
    found = []
    if base.is_symlink():
        raise Failure(f"{LIBRARY}/ is a symlink")
    if not base.is_dir():
        return found
    for path in sorted(base.rglob("*")):
        rel = path.relative_to(root).as_posix()
        if path.is_symlink():
            raise Failure(f"{rel}: symlinks are not allowed")
        if path.is_file() and path.suffix == ".lean":
            found.append(rel)
    return found


def check_upstream(root, rel, i, ref, text):
    where = f"{rel}: upstream_code[{i}]"
    keys(ref, UPSTREAM_KEYS, where)
    if not isinstance(ref["repo"], str) or not REPO.fullmatch(ref["repo"]):
        raise Failure(f"{where}: repo must be owner/name")
    if not isinstance(ref["revision"], str) or not HEX40.fullmatch(ref["revision"]):
        raise Failure(f"{where}: revision must be a full 40-hex commit, not a branch or tag")
    if not normalized(ref["path"], ""):
        raise Failure(f"{where}: path must be a normalized relative path")
    if ref["url"] != f"https://github.com/{ref['repo']}/blob/{ref['revision']}/{ref['path']}":
        raise Failure(f"{where}: url must be the immutable blob URL of repo, revision and path")
    for field in ("sha256", "license_file_sha256"):
        if not isinstance(ref[field], str) or not HEX64.fullmatch(ref[field]):
            raise Failure(f"{where}: {field} must be a lowercase sha256")
    if ref["license"] not in ALLOWED_LICENSES:
        raise Failure(f"{where}: license must be one of {sorted(ALLOWED_LICENSES)}")
    lf = ref["license_file"]
    if not normalized(lf, LICENSE_DIR) or not (root / lf).is_file() or (root / lf).is_symlink():
        raise Failure(f"{where}: license_file must be an existing file under {LICENSE_DIR}")
    if sha256((root / lf).read_bytes()) != ref["license_file_sha256"]:
        raise Failure(f"{where}: license_file_sha256 does not match {lf}")
    nonempty_str(ref["notice"], f"{where}.notice")
    if ref["notice"] not in text:
        raise Failure(f"{where}: the upstream notice is not kept verbatim in the imported file")


def check_review(rel, entry):
    review = entry.get("source_review")
    if review is None:
        hint = " (historical labels are not a source review)" if "historical_labels" in entry else ""
        raise Failure(f"{rel}: every record needs a source_review{hint}")
    keys(review, REVIEW_KEYS, f"{rel}: source_review")
    if review["status"] != "faithful":
        raise Failure(f"{rel}: source_review.status must be 'faithful'; withhold unreviewed or unfaithful statements")
    if review["statements"] != entry["statements"]:
        raise Failure(f"{rel}: source_review.statements must list exactly the record's statements")
    nonempty_str(review["comparison"], f"{rel}: source_review.comparison")
    if not isinstance(review["sources"], list) or not review["sources"]:
        raise Failure(f"{rel}: source_review.sources must name at least one source")
    for j, source in enumerate(review["sources"]):
        keys(source, SOURCE_KEYS, f"{rel}: source_review.sources[{j}]", required={"citation"})
        nonempty_str(source["citation"], f"{rel}: source_review.sources[{j}].citation")
        if "url" in source:
            https_url(source["url"], f"{rel}: source_review.sources[{j}].url")


def check_entry(root, entry):
    if not isinstance(entry, dict) or not isinstance(entry.get("path"), str):
        raise Failure("every entry needs a string path")
    rel = entry["path"]
    keys(entry, ENTRY_KEYS, rel, required=ENTRY_KEYS - {"source_review", "historical_labels"})
    if not normalized(rel, LIBRARY + "/") or not rel.endswith(".lean"):
        raise Failure(f"{rel}: path must be a normalized OpenConjectures/... .lean path")
    if not all(IDENTIFIER.fullmatch(part) for part in rel[: -len(".lean")].split("/")):
        raise Failure(f"{rel}: every path component must be a plain Lean identifier")
    path = root / rel
    if path.is_symlink() or not path.is_file():
        raise Failure(f"{rel}: no such regular file")
    data = path.read_bytes()
    if entry["imported_sha256"] != sha256(data):
        raise Failure(f"{rel}: imported_sha256 does not match the file")
    text = data.decode("utf-8")
    try:
        code = source_diagnostics.clean_source(text)
        defined = closed_propositions(path, code)
    except source_diagnostics.ScanError as error:
        raise Failure(f"{rel}: {error}") from error
    hit = FORBIDDEN.search(code)
    if hit:
        raise Failure(f"{rel}: forbidden token '{hit.group(0)}' (conjectures are never assumed, admitted or wanted)")
    for module in re.findall(r"(?m)^\s*(?:public\s+)?import\s+(\S+)", code):
        if module.split(".")[0] not in ALLOWED_IMPORT_ROOTS:
            raise Failure(f"{rel}: may not import {module}")
    statements = entry["statements"]
    if not isinstance(statements, list) or any(not isinstance(s, str) for s in statements):
        raise Failure(f"{rel}: statements must be a list of fully qualified names")
    if len(set(statements)) != len(statements):
        raise Failure(f"{rel}: duplicate statement names")
    for name in statements:
        if not all(IDENTIFIER.fullmatch(part) for part in name.split(".")):
            raise Failure(f"{rel}: statement {name} must be a dotted name of plain identifiers")
        if not name.startswith(LIBRARY + ".") or defined.count(name) != 1:
            raise Failure(f"{rel}: statement {name} is not a closed `Prop` definition of this file "
                          f"(defined here: {sorted(defined)})")
    unreviewed = sorted(set(defined) - set(statements))
    if unreviewed:
        raise Failure(f"{rel}: closed propositions without a source review: {unreviewed}")
    check_review(rel, entry)
    if "historical_labels" in entry:
        keys(entry["historical_labels"], HISTORICAL_KEYS, f"{rel}: historical_labels", required=set())
        for k, v in entry["historical_labels"].items():
            nonempty_str(v, f"{rel}: historical_labels.{k}")
    ups = entry["upstream_code"]
    if not isinstance(ups, list) or not ups:
        raise Failure(f"{rel}: upstream_code must name the immutable public code the file was copied from")
    seen = set()
    for i, ref in enumerate(ups):
        check_upstream(root, rel, i, ref, text)
        key = (ref["repo"], ref["revision"], ref["path"])
        if key in seen:
            raise Failure(f"{rel}: duplicate upstream_code entry")
        seen.add(key)


def load(root):
    mpath = root / MANIFEST
    if mpath.is_symlink() or not mpath.is_file():
        raise Failure(f"{MANIFEST} is missing")
    raw = mpath.read_text(encoding="utf-8")
    # A manifest contains citation prose, like the regular blobs scanned by the
    # public-reference gate. Keep its reviewed DOI/URL recognition; other rules
    # and non-citation matches remain strict.
    findings = check_public_references.scan(raw, MANIFEST, citation_start=0)
    if findings or findings.truncated:
        raise Failure(f"{MANIFEST}: non-public reference(s): {[f['rule'] for f in findings]}")
    manifest = json.loads(raw)
    keys(manifest, TOP_KEYS, MANIFEST)
    if manifest["schema"] != SCHEMA or manifest["library"] != LIBRARY:
        raise Failure(f"{MANIFEST}: schema must be {SCHEMA} for library {LIBRARY}")
    if not isinstance(manifest["entries"], list):
        raise Failure(f"{MANIFEST}: entries must be a list")
    return manifest["entries"]


def check(root):
    root = Path(root)
    entries = load(root)
    paths = [e.get("path") if isinstance(e, dict) else None for e in entries]
    if len(set(map(str, paths))) != len(paths) or len({str(p).casefold() for p in paths}) != len(paths):
        raise Failure(f"{MANIFEST}: duplicate entry paths")
    if paths != sorted(paths, key=str):
        raise Failure(f"{MANIFEST}: entries must be sorted by path")
    for entry in entries:
        check_entry(root, entry)
    missing = sorted(set(library_sources(root)) - set(paths))
    if missing:
        raise Failure(f"OpenConjectures sources without a provenance record: {missing}")
    return len(entries)


def compiled(root, emit=None):
    entries = load(Path(root))
    modules = [e["path"][: -len(".lean")].replace("/", ".") for e in entries]
    source = open_conjectures_inventory(list(zip(modules, (e["statements"] for e in entries))))
    if emit:
        Path(emit).write_text(source)
        return len(entries)
    if not entries:
        return 0
    with tempfile.NamedTemporaryFile("w", suffix=".lean", prefix="atlas-open-conjectures-", delete=False) as handle:
        handle.write(source)
    try:
        result = subprocess.run(["lake", "env", "lean", handle.name], cwd=root, capture_output=True, text=True)
    finally:
        os.unlink(handle.name)
    output = (result.stdout + result.stderr).strip()
    if result.returncode != 0:
        raise Failure("compiled statements do not match the records:\n" + output)
    # A run that printed no inventory line did not check anything.
    if OPEN_CONJECTURES_INVENTORY_DONE.format(len(entries)) not in output:
        raise Failure("the compiled inventory check did not report checking every recorded module:\n" + output)
    return len(entries)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--compiled", action="store_true")
    group.add_argument("--emit-lean", metavar="FILE")
    args = parser.parse_args(argv)
    try:
        n = check(args.root)
        if args.compiled or args.emit_lean:
            compiled(args.root, args.emit_lean)
    except (Failure, json.JSONDecodeError, UnicodeDecodeError) as error:
        print(f"FAIL [open-conjectures provenance]: {error}", file=sys.stderr)
        return 1
    mode = " and matched to the compiled inventory" if args.compiled else ""
    print(f"ok [open-conjectures provenance]: {n} records, every OpenConjectures source covered{mode}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
