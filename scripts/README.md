# Repository scripts

The scripts that check, build and maintain ATLAS. Run them from the repository root. Which checks a pull request must
pass, which workflow runs each, and what a pull request skips: [GitHub CI](../docs/infra/github-ci.md).

| Path | What it holds | Entry points |
| --- | --- | --- |
| `check.sh` | the checks, as CI's `repository integrity` and `build` run them | `scripts/check.sh [preflight\|build]` |
| `test_scripts.sh` | the script tests that need only the standard library | `bash scripts/test_scripts.sh` |
| [`checks/`](checks/) | what `check.sh` runs, the Source diagnostics and Public references checks, and the advisory duplicate check | `check_health.sh`, `check_diagnostics.sh`, `check_declaration_collisions.sh`, `check_axioms.sh`, `check_public_references.py`, `duplicate_check.py` |
| [`graph/`](graph/) | the graph's tools: sync with the Lean, graph-sync batches, page, card and map checks, the task picker | `sync_wiki.py`, `graph_batch.py`, `check_pages.py`, `cards.py`, `card_moves.py`, `regroup_folder.py`, `next_task.py` |
| [`website/`](website/) | the website build | |
| [`landing/`](landing/) | landing pull requests | `preflight.py`, `merged_list.py` |
| [`bump/`](bump/) | Lean and Mathlib bumps | |
| `ci_scope.py` | which of CI's checks a pull request needs | run by the workflows |
| `check_copyright.py`, `check_lake_surface.py` | the copyright headers; the Lake surface and its pins | run by `check.sh` |

The graph's data also sits here, read and written by path by the tools and CI: `taxonomy.json`, `wiki-sync.json`, the
card move ledger (`card-moves.jsonl` and `card-moves.d/`), `mathlib-moves.d/`, `mathgraph-map.jsonl` and
`graph-batch-resolved.txt`. Rules: [the graph rules](../docs/graph/rules.md),
[maintaining the graph](../docs/graph/maintaining.md) and [cards](../docs/graph/cards.md).

`checks/duplicate_check.py` is the advisory duplicate check that reviewers and authors run on a branch. It lists the
existing theorems and planned pages nearest to each new theorem, wanted statement and planned page for an agent to
judge by [`checks/duplicate_check/RUBRIC.md`](checks/duplicate_check/RUBRIC.md), as the
[atlas-duplicate-check](../.agents/skills/atlas-duplicate-check/SKILL.md) skill says
(`python3 scripts/checks/duplicate_check.py --help`). Run the listing only where no secret is reachable. Listing needs
only Python and Git; judging is one model judgment per new item. No CI job runs it on pull requests; CI runs its unit
tests, with a fake judge, and never calls a model.

## Temporary shims

`card_moves.py` and `cards.py`, at the root of `scripts/`, run `graph/card_moves.py` and `graph/cards.py` with the same
arguments, because CI and Blueprint Pages still call these paths. New code uses the new paths; the two shims go once
the workflows have moved.

## Running the checks

`scripts/check.sh preflight` runs the quick checks: the layout, the shell syntax of every script, `test_scripts.sh`,
the library policy (`checks/check_health.sh`) and the copyright headers. `scripts/check.sh build` builds the libraries,
then checks their compiler diagnostics, that all their modules load together, and the compiled trust and dependency
policy. With no argument, it runs both. Every check runs and every failure is reported.

| Variable | Effect |
| --- | --- |
| `ATLAS_CHECK_FAIL_FAST=1` | `check.sh` stops at the first failing check; CI sets it for merge groups |
| `ATLAS_TOOL_TESTS=skip` | `test_scripts.sh` leaves out its tool test suites; CI sets it when `ci_scope.py` says a pull request cannot affect them |
| `ATLAS_AUDIT_WORKERS=N` | the compiled audit runs N batches at once; by default, as many as the memory holds at 6 GiB each |

When the collision check fails, two modules that never import each other declare the same name. Keep one declaration
and import its module where the other was used, or make a declaration that only its own test file uses `private`.

## Tests

Each script's tests sit beside it, as `test_<name>.py`; one file runs with
`python3 -m unittest discover -s scripts/<folder> -p test_<name>.py`. The graph and website tests need AutoformBot
(`autoform/`, in its locked environment: `uv run --locked --project autoform`) and the site's Python packages; the
Blueprint Pages workflow runs them from the root, as `python -m unittest scripts.graph.test_sync_wiki` and so on.
`MirrorTest` in `checks/test_duplicate_check.py` needs AutoformBot too, and no workflow runs it: after a change to the
readers it compares, run it as
`uv run --locked --project autoform python -m unittest scripts.checks.test_duplicate_check.MirrorTest`.
