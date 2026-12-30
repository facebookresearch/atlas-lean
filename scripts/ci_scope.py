#!/usr/bin/env python3
"""Which of CI's checks a pull request needs, from the paths its merge commit changes.

    git diff-tree -r -z --no-commit-id --name-only HEAD^1 HEAD -- > PATHS
    git show HEAD^1:scripts/ci_scope.py -- | python3 -I - PATHS

.github/workflows/ci.yml runs the copy of the commit a change is based on, never the change's own, so that no change
skips its own tests: an edit here counts from the next change on. It asks on pull requests: merge groups, pushes,
scheduled and manual runs run every check without asking, but for the slow tests of `check the graph`,
of which a push leaves some out by what changed since its base. It prints one line per check it can skip:

- `build=false` when every changed path is one that the build never reads: graph data (the wiki's
  folder, blueprint/ or graph/, the graph's data files in scripts/ and the card move ledger's
  fragments, the .jsonl files directly in scripts/card-moves.d/), documentation (Markdown outside
  the wiki's folder, scripts/, .github/ and autoform/, and the agent guidance in .agents/ and
  .claude/), or autoform's tree, autoform/;
- `tool_tests=false` when every changed path is graph data, documentation or a Lean source of the nine libraries:
  the tool tests of scripts/test_scripts.sh read only scripts, workflows, the pins and autoform's tree, autoform/,
  which scripts/graph imports (its cards check asks autoform_cli.moved where a moved address leads), so a change
  there runs them; so do the tests of its slow suites marked `tool_test`, which `check the graph` then leaves out;
- `site_tests=false` when every changed path is documentation or a Lean source of the nine
  libraries, and none of the files in SITE_TEST_READS: the site-script tests of
  .github/workflows/blueprint-pages.yml read the graph's data, their own code, autoform and those
  files;
- `autoform_tests=false` when no changed path is in autoform/, the workflow that tests it,
  .github/workflows/ci.yml, whose `repository integrity` runs them, or a docs page its commands'
  --help names (ENGINE_TEST_INPUTS): autoform's own tests read only those.

Any other path, or no path at all, prints `true`. The workflow skips a check only on `false`, so a
failure here, or of its step, runs everything as before. Changed paths are never printed.

It reads no file but the listing, and imports only the standard library.
"""

from __future__ import annotations

import sys

# The graph's data files outside the wiki's folder, which graph checks read and the Lean build does not. The taxonomy,
# its bibliography and its links rows are in the wiki's folder since the graph data cutover.
GRAPH_FILES = frozenset({
    "scripts/card-moves.jsonl",
    "scripts/mathgraph-map.jsonl",
})


# autoform, which ATLAS keeps in its own tree: its tests read only this folder, and the Lean build never reads it.
ENGINE = "autoform"
# What autoform's tests read or run them: its tree, the workflow that runs them (`repository integrity`), and the docs
# pages its contributor commands' --help names, whose existence they check.
ENGINE_TEST_INPUTS = (
    ".github/workflows/ci.yml",
    "docs/contributing/picking-work.md",
    "docs/contributing/reviewing.md",
    "docs/contributing/workflow.md",
    "docs/contributing/working.md",
    "docs/graph/data.md",  # autoform/autoform_cli/README.md links its rendering-the-graph section, which a test checks
    "docs/infra/merging.md",
    "docs/infra/work-in-progress.md",
)


def engine(path: str) -> bool:
    return path == ENGINE or path.startswith(ENGINE + "/")


# The folder of the card move ledger's fragments: each fragment, a .jsonl file directly in it, is graph data, as the
# frozen file in GRAPH_FILES is; anything else below it is not.
FRAGMENTS = "scripts/card-moves.d/"


def fragment(path: str) -> bool:
    return path.startswith(FRAGMENTS) and path.count("/") == 2 and path.endswith(".jsonl")


# The wiki's folder, blueprint/ or, since the move, graph/, whose names scripts/graph/graph_folder.py holds (written
# out here: this script imports only the standard library).
WIKI_FOLDERS = ("blueprint/", "graph/")


def graph(path: str) -> bool:
    return path.startswith(WIKI_FOLDERS) or path in GRAPH_FILES or fragment(path)


LIBRARIES = ("MathlibExt", "MathlibExtTest", "CSLibExt", "CSLibExtTest", "PhyslibExt", "PhyslibExtTest",
             "Domains", "DomainsTest", "WantedExt")


def library_source(path: str) -> bool:
    """Whether *path* is a Lean file of the libraries, which only the Lean build and the libraries' checks read, so that
    a change of such files alone needs neither the tool tests nor the site tests: any Lean file under library/, where
    each library keeps its sources in library/<name>/ (library/tests/<name>/ for a test library, lakefile.toml's
    srcDir), or under a library's folder at the top, where the libraries were before. Lake builds neither a file
    outside those folders nor one at the top; the repository-integrity checks refuse both
    (scripts/checks/check_health.sh)."""
    parts = path.split("/")
    return path.endswith(".lean") and len(parts) > 1 and (parts[0] == "library" or parts[0] in LIBRARIES)


# What the site-script tests read besides the graph's data and their own code, from traces of their
# runs: scripts/graph/test_blueprint_taxonomy.py indexes four Lean modules.
SITE_TEST_READS = frozenset({
    "library/MathlibExt/Probability/Causality/PotentialOutcomes.lean",
    "library/MathlibExt/Probability/ChineseRestaurant.lean",
    "library/MathlibExt/Combinatorics/SimpleGraph/TreeMetric.lean",
    "library/Domains/Biology/StatisticalGenetics/MendelianRandomization.lean",
})


def documentation(path: str) -> bool:
    if path.startswith((".agents/", ".claude/")):
        return True
    return path.endswith(".md") and not path.startswith((*WIKI_FOLDERS, "scripts/", ".github/", ENGINE + "/"))


def needs_build(paths: list[str]) -> bool:
    return not paths or not all(graph(path) or documentation(path) or engine(path) for path in paths)


def needs_tool_tests(paths: list[str]) -> bool:
    return not paths or not all(graph(path) or documentation(path) or library_source(path) for path in paths)


def needs_site_tests(paths: list[str]) -> bool:
    return not paths or not all((documentation(path) or library_source(path)) and path not in SITE_TEST_READS
                                for path in paths)


def needs_autoform_tests(paths: list[str]) -> bool:
    return not paths or any(engine(path) or path in ENGINE_TEST_INPUTS for path in paths)


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print("usage: scripts/ci_scope.py PATHS (NUL-separated, as git diff-tree -z writes them)", file=sys.stderr)
        return 2
    with open(argv[1], "rb") as listing:
        paths = [path.decode("utf-8", "surrogateescape") for path in listing.read().split(b"\0") if path]
    build, tool_tests, site_tests = needs_build(paths), needs_tool_tests(paths), needs_site_tests(paths)
    autoform_tests = needs_autoform_tests(paths)
    print(f"build={'true' if build else 'false'}")
    print(f"tool_tests={'true' if tool_tests else 'false'}")
    print(f"site_tests={'true' if site_tests else 'false'}")
    print(f"autoform_tests={'true' if autoform_tests else 'false'}")
    print(f"Changed paths: {len(paths)}. build: {'runs' if build else 'skipped'}; "
          f"tool tests: {'run' if tool_tests else 'skipped'}; "
          f"site-script tests: {'run' if site_tests else 'skipped'}; "
          f"autoform's tests: {'run' if autoform_tests else 'skipped'}.", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
