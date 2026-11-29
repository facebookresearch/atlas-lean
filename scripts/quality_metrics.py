#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Deterministic source measures of the ATLAS libraries, for the control board.

    python3 scripts/quality_metrics.py --out ../quality-metrics/2026-11-27 [--mathlib ../mathlib4]
    python3 scripts/quality_metrics.py --out ../quality-metrics/pr-123 --base origin/main --ref HEAD

One run reads the committed `.lean` files of MathlibExt, CSLibExt, PhyslibExt and Domains at
`--ref` from Git, blanks comments and strings with source_diagnostics' lexer, and counts, per
library, the measures described in scripts/QUALITY_METRICS.md: proof length, inline claims,
long `simp only` lists, technical-debt options, code repeated verbatim across files, private
declarations and docstrings.
With `--mathlib`, it measures the Mathlib commit pinned by lake-manifest.json the same way,
as a control. With `--base`, it also measures the files that differ between `--base` and
`--ref`, before and after, and lists what the change adds of each regression.

It writes summary.json and summary.md into a new `--out` directory. The measures are
lexical, not elaborated: they describe the source text, are advisory, and gate nothing.
No Lean and no model is run, so CI may run it. The judged indicators are separate:
quality_eval.py (the Tau Ceti yes/no indicators against a Mathlib control) and
quality_review.py (rubric scores of sampled statements).
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import statistics
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Dict, Iterable, Iterator, List, Optional, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from source_diagnostics import COMMAND, HEADER_TOKEN, ScanError, clean_source  # noqa: E402

LIBRARIES = ("MathlibExt", "CSLibExt", "PhyslibExt", "Domains")
MATHLIB_EXCLUDED = ("Mathlib/Tactic/", "Mathlib/Util/", "Mathlib/Lean/", "Mathlib/Testing/", "Mathlib/Deprecated/")
REPO = Path(__file__).resolve().parents[1]

# Bump when a measure's definition changes, so that a break in a trend can be traced to it.
VERSION = 1
LONG_PROOF_LINES = (40, 100)
LONG_SIMP_ONLY = 8
REPEATED_LINE_CHARS = 40
THEOREM_KINDS = {"theorem", "lemma"}
DEFINITION_KINDS = {"def", "abbrev"}
DOCUMENTED_KINDS = {"theorem", "lemma", "def", "abbrev", "structure", "class", "inductive"}
DECLARATION_KINDS = DOCUMENTED_KINDS | {"instance", "opaque", "axiom", "constant", "theorem_wanted", "def_wanted"}

# Technical-debt markers: each hides a problem in one place instead of fixing it at its source.
DEBT = {
    "erw": re.compile(r"\berw\b"),
    "maxHeartbeats": re.compile(r"\bset_option\s+(?:synthInstance\.)?maxHeartbeats\b"),
    "backward_option": re.compile(r"\bset_option\s+backward\."),
    "linter_off": re.compile(r"\bset_option\s+linter\.[\w.]+\s+false\b"),
    "minus_instance": re.compile(r"\battribute\s*\[\s*-\s*instance\b"),
    "local_instance": re.compile(r"\blocal\s+instance\b|\battribute\s*\[\s*local\s+instance\b"),
    "with_unfolding_all": re.compile(r"\bwith_unfolding_all\b"),
    "omit_in": re.compile(r"\bomit\b[^\n]*\bin\b"),
}
CLAIM = re.compile(r"\b(?:have|suffices)\b")
SIMP_ONLY = re.compile(r"\bsimp(?:_all)?\s+only\s*\[([^\]]*)\]")
TOKEN = re.compile(r"[^\W\d][\w'!?.₀-₉]*|\d+|\S")


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, text=True).stdout


def blobs(repo: Path, ref: str, paths: List[str]) -> Iterator[Tuple[str, str]]:
    """(path, text) of each path that exists at `ref`, read with one `git cat-file --batch`."""
    if not paths:
        return
    proc = subprocess.run(["git", "-C", str(repo), "cat-file", "--batch"], check=True, capture_output=True,
                          input="".join(f"{ref}:{p}\n" for p in paths).encode())
    data, pos = proc.stdout, 0
    for path in paths:
        end = data.index(b"\n", pos)
        header, pos = data[pos:end].split(), end + 1
        if header[-1] == b"missing":
            continue
        size = int(header[2])
        yield path, data[pos:pos + size].decode("utf-8", errors="replace")
        pos += size + 1


def lean_paths(repo: Path, ref: str, roots: Iterable[str], excluded: Tuple[str, ...] = ()) -> List[str]:
    listed = git(repo, "ls-tree", "-r", "--name-only", ref, "--", *roots).splitlines()
    return [p for p in listed if p.endswith(".lean") and not p.startswith(excluded)]


# --------------------------------------------------------------------------- one file

def body_offset(code: str) -> Optional[int]:
    """Offset just after the first `:=` (or `where`, `|`) outside binders, if any."""
    depth = 0
    for match in HEADER_TOKEN.finditer(code):
        token = match.group()
        if token in ("(", "{", "[", "⦃"):
            depth += 1
        elif token in (")", "}", "]", "⦄"):
            depth = max(0, depth - 1)
        elif depth == 0 and token in (":=", "where", "|"):
            return match.end()
    return None


def documented(lines: List[str], line: int) -> bool:
    """Whether a `/-- ... -/` doc comment ends just above `line` (attribute lines skipped)."""
    k = line - 1
    while k >= 0 and lines[k].lstrip().startswith("@["):
        k -= 1
    if k < 0 or not lines[k].rstrip().endswith("-/"):
        return False
    while k >= 0 and "/-" not in lines[k]:
        k -= 1
    return k >= 0 and "/--" in lines[k]


def measure_file(text: str) -> Dict:
    """Counts of one file. Raises ScanError when the lexer cannot read it reliably."""
    code = clean_source(text)
    lines, code_lines = text.splitlines(), code.splitlines()
    commands = list(COMMAND.finditer(code))
    m: Dict = Counter()
    decls, proofs = [], []
    for index, command in enumerate(commands):
        kind = command.group("kind")
        if kind not in DECLARATION_KINDS:
            continue
        end = commands[index + 1].start() if index + 1 < len(commands) else len(code)
        span = code[command.start():end]
        line = code.count("\n", 0, command.start())
        head = code[command.start():command.end()]
        name_match = re.match(r"\s*([^\s:({\[⦃]+)", code[command.end():end])
        name = name_match.group(1) if name_match and kind != "instance" else ""
        decls.append(dict(kind=kind, name=name, line=line, private=bool(re.search(r"\bprivate\b", head)),
                          documented=documented(lines, line)))
        if kind in THEOREM_KINDS:
            offset = body_offset(span)
            proof = span[offset:] if offset is not None else ""
            proofs.append(dict(name=name, lines=sum(1 for l in proof.splitlines() if l.strip()),
                               tokens=len(TOKEN.findall(proof)), claims=len(CLAIM.findall(proof))))
    m["code_lines"] = sum(1 for l in code_lines if l.strip())
    m["long_lines"] = sum(1 for l in lines if len(l) > 100)
    m["declarations"] = len(decls)
    m["theorems"] = len(proofs)
    m["definitions"] = sum(d["kind"] in DEFINITION_KINDS for d in decls)
    m["instances"] = sum(d["kind"] == "instance" for d in decls)
    m["private"] = sum(d["private"] for d in decls)
    public = [d for d in decls if d["kind"] in DOCUMENTED_KINDS and not d["private"]]
    m["public"] = len(public)
    m["public_documented"] = sum(d["documented"] for d in public)
    m["claims"] = sum(p["claims"] for p in proofs)
    for limit in LONG_PROOF_LINES:
        m[f"long_proofs_{limit}"] = sum(p["lines"] > limit for p in proofs)
    m["long_simp_only"] = sum(1 for g in SIMP_ONLY.findall(code) if len([x for x in g.split(",") if x.strip()]) >= LONG_SIMP_ONLY)
    for key, pattern in DEBT.items():
        m[key] = len(pattern.findall(code))
    stripped = [l.strip() for l in code_lines]
    keylines = [l for l in stripped if len(l) >= REPEATED_LINE_CHARS
                and not l.startswith(("import ", "public import ", "open ", "set_option "))]
    documented_names = sorted(d["name"] for d in public if d["documented"] and d["name"])
    theorem_names = sorted(d["name"] for d in decls if d["kind"] in THEOREM_KINDS and d["name"])
    return dict(counts=dict(m), proof_tokens=[p["tokens"] for p in proofs], keylines=keylines,
                documented_names=documented_names, theorem_names=theorem_names)


# --------------------------------------------------------------------------- aggregation

def per_thousand(value: float, theorems: int) -> Optional[float]:
    return round(1000 * value / theorems, 2) if theorems else None


def summarize(files: Dict[str, Dict]) -> Dict:
    """Measures of a set of files, keyed by path. Repetition is counted within the set."""
    total: Counter = Counter()
    for f in files.values():
        total.update(f["counts"])
    seen: Counter = Counter()
    for f in files.values():
        seen.update(set(f["keylines"]))
    keylines = sum(len(f["keylines"]) for f in files.values())
    repeated = sum(sum(seen[l] > 1 for l in f["keylines"]) for f in files.values())
    tokens = [t for f in files.values() for t in f["proof_tokens"]]
    th = total["theorems"]
    out = dict(files=len(files), code_lines=total["code_lines"], declarations=total["declarations"], theorems=th,
               definitions=total["definitions"], instances=total["instances"],
               claims_per_theorem=round(total["claims"] / th, 3) if th else None,
               median_proof_tokens=statistics.median(tokens) if tokens else None,
               **{f"long_proofs_{n}_per_1000": per_thousand(total[f"long_proofs_{n}"], th) for n in LONG_PROOF_LINES},
               long_simp_only_per_1000=per_thousand(total["long_simp_only"], th),
               repeated_line_share=round(repeated / keylines, 4) if keylines else None,
               private_share=round(total["private"] / total["declarations"], 4) if total["declarations"] else None,
               documented_share=round(total["public_documented"] / total["public"], 4) if total["public"] else None,
               long_lines_per_1000_code_lines=round(1000 * total["long_lines"] / total["code_lines"], 2) if total["code_lines"] else None,
               debt={k: total[k] for k in DEBT})
    return out


def measure_tree(repo: Path, ref: str, roots: Iterable[str], excluded: Tuple[str, ...] = ()) -> Tuple[Dict[str, Dict], List[Dict]]:
    files, errors = {}, []
    for path, text in blobs(repo, ref, lean_paths(repo, ref, roots, excluded)):
        try:
            files[path] = measure_file(text)
        except ScanError as exc:
            errors.append(dict(path=path, error=str(exc)))
    return files, errors


# --------------------------------------------------------------------------- change between two commits

REGRESSIONS = ("long_proofs_40", "long_proofs_100", "long_simp_only", "claims", *DEBT.keys())


def change(repo: Path, base: str, ref: str) -> Dict:
    """Before/after counts on the library files that differ between `base` and `ref`."""
    changed = [p for p in git(repo, "diff", "--name-only", "--no-renames", base, ref, "--", *LIBRARIES).splitlines()
               if p.endswith(".lean")]
    before = {}
    after = {}
    errors = []
    for which, rev in ((before, base), (after, ref)):
        for path, text in blobs(repo, rev, changed):
            try:
                which[path] = measure_file(text)
            except ScanError as exc:
                errors.append(dict(path=path, rev=rev, error=str(exc)))
    total_before, total_after = Counter(), Counter()
    for f in before.values():
        total_before.update(f["counts"])
    for f in after.values():
        total_after.update(f["counts"])
    keys = sorted(set(total_before) | set(total_after))
    delta = {k: total_after[k] - total_before[k] for k in keys if total_after[k] != total_before[k]}
    added = []
    for path in changed:
        b = before.get(path, {}).get("counts", {})
        a = after.get(path, {}).get("counts", {})
        for key in REGRESSIONS:
            if a.get(key, 0) > b.get(key, 0):
                added.append(dict(path=path, measure=key, added=a[key] - b.get(key, 0)))
    removed_documented = sorted(
        f"{path}: {name}" for path in changed
        for name in set(before.get(path, {}).get("documented_names", [])) - set(after.get(path, {}).get("documented_names", [])))
    return dict(base=git(repo, "rev-parse", base).strip(), ref=git(repo, "rev-parse", ref).strip(),
                files=len(changed), delta=delta, added=added, removed_documented=removed_documented,
                scan_errors=errors)


# --------------------------------------------------------------------------- report

COLUMNS = (
    ("theorems", "Theorems"),
    ("claims_per_theorem", "`have`/`suffices` per theorem"),
    ("median_proof_tokens", "Median proof tokens"),
    ("long_proofs_40_per_1000", "Proofs > 40 lines per 1,000 theorems"),
    ("long_proofs_100_per_1000", "Proofs > 100 lines per 1,000 theorems"),
    ("long_simp_only_per_1000", "`simp only` lists of 8+ per 1,000 theorems"),
    ("repeated_line_share", "Code lines repeated in another file"),
    ("private_share", "Private declarations"),
    ("documented_share", "Public declarations with a docstring"),
)


def markdown(summary: Dict) -> str:
    groups = dict(summary["libraries"])
    groups["All four"] = summary["all"]
    if summary.get("control"):
        groups["Mathlib (pinned)"] = summary["control"]
    names = list(groups)
    out = [f"# Source quality measures at `{summary['commit'][:12]}`", "",
           "| Measure | " + " | ".join(names) + " |", "|---|" + "---:|" * len(names)]
    for key, label in COLUMNS:
        out.append(f"| {label} | " + " | ".join("" if groups[g].get(key) is None else str(groups[g][key]) for g in names) + " |")
    for key in DEBT:
        out.append(f"| `{key}` | " + " | ".join(str(groups[g]["debt"][key]) for g in names) + " |")
    ch = summary.get("change")
    if ch:
        out += ["", f"## Change `{ch['base'][:12]}`..`{ch['ref'][:12]}` ({ch['files']} files)", ""]
        out += [f"- adds {a['added']} `{a['measure']}` in `{a['path']}`" for a in ch["added"]] or ["- adds none of the measured regressions"]
        out += [f"- removes documented `{x}`" for x in ch["removed_documented"]]
    return "\n".join(out) + "\n"


def run(args: argparse.Namespace, repo: Optional[Path] = None) -> Dict:
    repo = repo or REPO
    out = Path(args.out)
    if out.exists():
        sys.exit(f"{out} exists; use a new directory")
    commit = git(repo, "rev-parse", args.ref).strip()
    by_library, errors, every = {}, [], {}
    for lib in LIBRARIES:
        files, errs = measure_tree(repo, commit, [lib])
        by_library[lib] = summarize(files)
        errors += errs
        every.update(files)
    summary = dict(tool="quality_metrics", version=VERSION, generated=dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
                   commit=commit, libraries=by_library, all=summarize(every))
    if args.mathlib:
        manifest = json.loads(git(repo, "show", f"{commit}:lake-manifest.json"))
        rev = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
        files, errs = measure_tree(Path(args.mathlib), rev, ["Mathlib"], MATHLIB_EXCLUDED)
        summary["control"] = dict(mathlib_commit=rev, **summarize(files))
        errors += [dict(e, tree="mathlib") for e in errs]
    if args.base:
        summary["change"] = change(repo, args.base, commit)
    summary["scan_errors"] = errors
    out.mkdir(parents=True)
    (out / "summary.json").write_text(json.dumps(summary, indent=1, ensure_ascii=False) + "\n")
    (out / "summary.md").write_text(markdown(summary))
    print(json.dumps({k: summary["all"][k] for k in ("files", "theorems", "claims_per_theorem", "long_proofs_100_per_1000")}))
    return summary


def main(argv: Optional[List[str]] = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out", required=True, help="new directory for summary.json and summary.md")
    parser.add_argument("--ref", default="HEAD", help="commit to measure (default HEAD)")
    parser.add_argument("--base", help="also report the change from this commit to --ref")
    parser.add_argument("--mathlib", help="a mathlib4 Git checkout holding the commit lake-manifest.json pins")
    run(parser.parse_args(argv))


if __name__ == "__main__":
    main()
