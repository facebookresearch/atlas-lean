# Repository scripts

The scripts that check, build and maintain ATLAS, one folder per mechanism. Run them from the repository root. What a
pull request must pass, and the workflows that run these scripts, are in
[docs/infra/checks.md](../docs/infra/checks.md).

| Folder | What it holds |
| --- | --- |
| [`checks/`](checks/) | the repository's checks, which `check.sh` and the required workflows run |
| [`graph/`](graph/) | the wiki graph: its sync, batches, cards, page checks and task picker |
| [`website/`](website/) | the website build: the Mathlib pages, the site check and the GitHub Pages packing |
| [`landing/`](landing/) | landing pull requests |
| [`metrics/`](metrics/) | how the pipeline and the library fare |
| [`bump/`](bump/) | Lean and Mathlib bumps |

Each script's tests sit beside it, as `test_<name>.py`.

## `checks/`: the repository's checks

Run `scripts/check.sh` from the repository root. With no argument it performs the deterministic preflight checks,
enforces the library trust and dependency policies, and builds `MathlibExt`, `CSLibExt`, `PhyslibExt`, `Domains`,
`WantedExt`, `MathlibExtTest`, `CSLibExtTest`, `PhyslibExtTest`, and `DomainsTest`.

Use `scripts/check.sh preflight` for the fast structure and shell checks (it runs `scripts/test_scripts.sh` and the
library policy, `checks/check_health.sh`), or `scripts/check.sh build` to build the libraries and inspect compiler
diagnostics (`checks/check_diagnostics.sh`), axiom dependencies, unsafe declarations, direct imports, and library
layering (the compiled audit: `checks/check_axioms.sh`, `checks/audit_compiled_modules.py` and
`checks/audit_rebuilt_modules.py`). The build checks also import every module of the nine libraries that the compiled
audit checks into one environment, running their initializers (`checks/check_declaration_collisions.sh`); the
blueprint's dependency dump imports every module of `MathlibExt`, `CSLibExt`, `PhyslibExt`, `Domains`, and `WantedExt`
without running initializers. Both take their module list from `checks/list_v2_modules.sh`. Two modules that never
import each other each build on their own even when they declare the same name; when Lean refuses to load them
together, this check fails and prints Lean's error. Keep one declaration and import its module where the other was
used, or make a declaration that only its own test file uses `private`. The check also rejects a module whose directory
or file name is not a Lean identifier, since Lean tools cannot import such a module by name, and a source path that
Git tracks but the audit's directory walk does not find, or the reverse. The build checks run in this order: the build
with its compiler diagnostics, this collision check, then the compiled audit of trust and dependency policies, which
takes longer than the collision check. Every check runs and every failure is reported, unless
`ATLAS_CHECK_FAIL_FAST=1`, which CI sets for merge groups: `scripts/check.sh` then stops at the first failing check.

With `ATLAS_TOOL_TESTS=skip`, `scripts/test_scripts.sh` leaves out the tool test suites at its end, whose tests read
only scripts, workflows and the pins. CI sets it only on a pull request whose every changed path is graph data,
documentation or a Lean file of the nine libraries (`ci_scope.py`, at the root); every other run, merge groups and pushes
included, runs them. The compiled audit runs its batches in parallel, as many as the available memory holds at 6 GiB
each; on a shared machine, `ATLAS_AUDIT_WORKERS=N` sets the count (`1` runs them one after another). Preflight also
validates the semantic Lake target graph (`check_lake_surface.py`), so that no other package enters the root build
through a glob, dependency, or extra target. The approved `theorem_wanted` and `def_wanted` source forms are enforced in review using
`docs/contributing/reviewing.md` and the pull request checklist.

Also here: `check_duplicate_defs.py` and `check_hypothesis_debt.py`, on `source_diagnostics.py`, for the Source
diagnostics workflow; and `check_public_references.py`, the advisory Public references check
([public references](../docs/contributing/public-references.md)).

`duplicate_check.py` is the advisory duplicate check that reviewers and authors run on a branch. It lists the existing
theorems and planned pages nearest to each new theorem, wanted statement and planned page for an agent to judge by
[`duplicate_check/RUBRIC.md`](checks/duplicate_check/RUBRIC.md), as the
[atlas-duplicate-check](../.agents/skills/atlas-duplicate-check/SKILL.md) skill says
(`python3 scripts/checks/duplicate_check.py --help`). Listing needs only Python and Git; judging is one model
judgment per new item. No CI job runs it on pull requests; CI runs its unit tests, with a fake judge, and never calls
a model.

## `graph/`: the wiki graph

- `sync_wiki.py` keeps the wiki in step with the Lean; `generate_wiki.py` holds the taxonomy and folder-page rules it
  shares with the other tools.
- `graph_batch.py` makes and verifies graph-sync batches; `regroup_folder.py` regroups an overfull folder.
- `check_pages.py` checks the pages a pull request writes; `cards.py` and `card_moves.py` check the cards and the card
  move ledger.
- `extract_v2_lean_dependencies.py`, with `dump_v2_dependencies.lean`, extracts the Lean facts the wiki is built from.
- `check_mathgraph_map.py` checks the map of the pages imported from mathgraph
  ([The map](../docs/graph/maintaining.md#the-map)).
- `next_task.py` is the task picker, AutoformBot's too (`.agents/worker/work.toml`).
- `graph_folder.py` decides the wiki's folder, `graph/` or, before the move, `blueprint/`, of a commit (`at`, and
  `laid_out` to read one commit in another's folder) or of a checkout (`checkout`, and `consistent`, which also holds it
  to the checkout's commit); a tree with both folders, neither roadmap or an empty one is a `FolderError`, never a
  default. The workflows run its command line and keep the answer in their environment variable `GRAPH_DIR`; no
  script defines a constant of that name. By design, the scripts that read the wiki fail closed when run from an
  archive of `scripts/` alone, with no wiki beside it: run them from a full worktree of main.

Rules: [the graph rules](../docs/graph/rules.md), [maintaining the graph](../docs/graph/maintaining.md),
[cards](../docs/graph/cards.md) and [the graph in pull requests](../docs/contributing/graph-in-pull-requests.md). The
graph's data stays at the root of `scripts/` (below).

## `website/`: the website build

`build_mathlib_pages.py` (with `mathlib_link.py` and `mathlib_pages.css`) writes the Mathlib pages from the graph that
`extract_mathlib_graph.py` and `dump_mathlib_dependencies.lean` extract; `check_blueprint_site.py` checks the built
site; `pack_pages_site.py` and `pages_packing.js` pack it for GitHub Pages, and `pages_size.sh` checks its size. Blueprint
Pages runs them. Rules: [the website](../docs/infra/website.md), [Mathlib pages](../docs/graph/mathlib-pages.md) and
[the Mathlib layer](../docs/graph/mathlib-layer.md).

## `landing/`: landing pull requests

`preflight.py` says whether a pull request can be queued; `merged_list.py` lists the merges of `main`;
`test_merge_queue_checks.py` holds the required workflows to their triggers. Rules:
[merging](../docs/infra/merging.md).

For a pull request that conflicts with `main` only in bookkeeping files, `remerge_bookkeeping.py` merges `main` into
its head in a temporary worktree and resolves those files mechanically. It merges `graph/links/*.jsonl` row by row,
keyed by article id, and the placements of `scripts/taxonomy.json` keyed by module; it regenerates
`scripts/wiki-sync.json` with the scoped sync and lists the head's items on conflicting folder pages, each in its own
section, with the sync's own helpers (these two need Autoform). It refuses any other conflict, and does nothing when the
head merges into `main` cleanly. Run from an up-to-date checkout of `main` (never from the pull request's branch, as for
`landing/preflight.py`), it never runs the head's code. As a guard against a stale or wrong checkout, it refuses when its
own code differs from `main`'s: before it imports anything of `scripts/`, it compares that folder with `main`'s at
`--main`, and refuses when a file differs, is missing or is extra (untracked files of `__pycache__` folders aside, as
it reads no cached bytecode). A branch's own copy of this script is the head's code and is not bound by that guard.
Every script it runs on the merge (`graph/sync_wiki.py` and the checks) is `main`'s, at the commit `--main` names,
copied out of Git into a folder of its own and run on the worktree as data, in a scrubbed environment (no token,
credential helper, askpass, SSH agent or proxy setting, a PATH with no folder of the worktree, an empty home, and a Git
that reaches no network). No Git command on the worktree, its own or a child's, runs a hook, filter, LFS or submodule.
It refuses a head that changes any file it runs, `website/mkdocs.yml` included, or any `.gitattributes`, `.lfsconfig`
or `.gitmodules`. Its checks are `main`'s move-ledger check and taxonomy tests, and `autoform check`; it runs neither
`scripts/check.sh` nor the build, which CI runs on the pushed head, and it never pushes. Give it the commit that was
approved:

```sh
git fetch origin main +pull/<number>/head:pr-<number>   # again after any push to the pull request
python3 scripts/landing/remerge_bookkeeping.py --head <approved commit> --proof proof.json   # dry run
python3 scripts/landing/remerge_bookkeeping.py --head <approved commit> --commit --branch remerge/pr-<number>
```

`--proof` writes the mechanical proof: the merge differs from Git's own merge of the head and `main` only in the
resolved files, all of them bookkeeping files; the links files and the taxonomy keep every row and entry that neither
side removed. Pushed, the merge is a new head: it needs the approval that docs/infra/merging.md (How PRs merge)
requires of any head, and the proof file is the evidence for that review. The exit status is 0 when resolved, 2 when
refused, 3 when there is no conflict and 4 when a check failed; see `scripts/landing/remerge_bookkeeping.py --help`.

## `metrics/`: how the pipeline and the library fare

For the pull-request pipeline health report (where pull requests wait, why throughput moved, the merge queue, review
and queueing capacity, the ready tasks' runway and CI), see [`pipeline_health.md`](metrics/pipeline_health.md):
`pipeline_health.py`, with `pipeline_health_html.py`, reads GitHub and the published task lists, or replays a saved
snapshot offline; its tests need no network.

For the regular quality review, which scores a sample of public statements on faithfulness, tactics, Mathlib
conventions and code quality with an LLM judge, see [`quality_review/RUBRICS.md`](metrics/quality_review/RUBRICS.md)
and `scripts/metrics/llm_metrics.py statement-quality --help`. The judge is fixed to GPT-6.2 Sol, with no fallback. Run
it on Linux with Codex CLI and access to `gpt-6.2-sol`. It checks the source-only shell sandbox before judging.
`cost_usd` is `null` because the CLI does not report a dollar amount. Keep the first Sol run separate from earlier
Sonnet runs when comparing scores over time. For the reproducible, opt-in Tau Ceti quality evaluation of maintained
Atlas libraries (`scripts/metrics/llm_metrics.py tau-ceti prepare|judge|report`, with `quality_symbols.lean`), see
[`QUALITY_EVAL.md`](metrics/QUALITY_EVAL.md). Their deterministic tests run in preflight; repository CI never calls a
judge.

For the landmark benchmark readiness metric, which rates how far the stack is from formalizing the 89 theorems of the
control board's landmark benchmark with Claude Code judges and a separate review of every moved rating
(`scripts/metrics/llm_metrics.py readiness prepare|judge|review|report`), see
[`readiness/README.md`](metrics/readiness/README.md). Its deterministic tests run in preflight; repository CI never
calls a judge.

## `bump/`: Lean and Mathlib bumps

`pinned_bump.py`, run by the Bump pinned release, Bump guard and Bump build cache workflows, and `bump_branch.py`, which
a maintainer runs to merge `main` into a bump branch. Rules: [version bumps](../docs/infra/version-bumps.md).

## At the root of `scripts/`

- `check.sh` and `test_scripts.sh`: the checks' and the tests' entry points, which CI runs by these paths.
- `worker`: AutoformBot's worker loop on this checkout, with the engine in `autoform/` as upstream `main` has it
  ([scaling](../docs/infra/scaling.md)).
- The graph's data, which the tools, CI and the maintainers' batch tools read and write by path: `taxonomy.json`,
  `wiki-sync.json`, `card-moves.jsonl`, `card-moves.d/`, `mathlib-moves.d/`, `mathgraph-map.jsonl` and
  `graph-batch-resolved.txt`; and `requirements-blueprint.txt`, the site's Python packages for a local build.
- `check_copyright.py`, the copyright headers, which `check.sh` and its own tests run by this path; and
  `check_lake_surface.py`, the Lake surface and pin policy, at the path `bump/pinned_deps.json` names.
- `ci_scope.py`, which decides which of CI's checks a pull request needs, at the path the workflows and the
  maintainers' tools read it by, with its tests, `test_ci_scope.py`.
- The temporary shims below, and their tests, `test_shims.py`.

### Temporary shims

These files at the root of `scripts/` stand for scripts that moved, so that callers that still use the old paths
(people, agents, the worker and the maintainers' tools) keep working:

| Old path | Moved to |
| --- | --- |
| `scripts/sync_wiki.py` | `scripts/graph/sync_wiki.py` |
| `scripts/generate_wiki.py` | `scripts/graph/generate_wiki.py` |
| `scripts/graph_batch.py` | `scripts/graph/graph_batch.py` |
| `scripts/card_moves.py` | `scripts/graph/card_moves.py` |
| `scripts/cards.py` | `scripts/graph/cards.py` |
| `scripts/check_pages.py` | `scripts/graph/check_pages.py` |
| `scripts/next_task.py` | `scripts/graph/next_task.py` |
| `scripts/regroup_folder.py` | `scripts/graph/regroup_folder.py` |
| `scripts/extract_v2_lean_dependencies.py` | `scripts/graph/extract_v2_lean_dependencies.py` |
| `scripts/merged_list.py` | `scripts/landing/merged_list.py` |
| `scripts/remerge_bookkeeping.py` | `scripts/landing/remerge_bookkeeping.py` |
| `scripts/check_public_references.py` | `scripts/checks/check_public_references.py` |
| `scripts/check_health.sh` | `scripts/checks/check_health.sh` |
| `scripts/check_blueprint_site.py` | `scripts/website/check_blueprint_site.py` |
| `scripts/pack_pages_site.py` | `scripts/website/pack_pages_site.py` |
| `scripts/pages_packing.js` | `scripts/website/pages_packing.js` |

Run, a shim runs the moved script with the same arguments and the `sys.path` a direct run gives it (its own folder
first, `scripts/` off it, and nothing imported from `scripts/` before), and the moved script reads its data from the
root of the repository, as at its new path. Imported (with only `scripts/` on `sys.path`, or as `scripts.<name>`), a Python shim
is the moved module itself, the same module object. `check_health.sh` runs the moved script, and `pages_packing.js`
runs it under Node. CI runs the new paths, but for CI's move-ledger check and Blueprint Pages' card steps, which still
run `scripts/card_moves.py` and `scripts/cards.py`, the commands the maintainers' tools look for. New code and
documentation use the new paths. The shims go together, in one change, once their last callers have moved: not before
graph batch 8 has landed, and about a week after the regroup. `test_shims.py` and the shim test of
`graph/test_graph_batch.py` hold them to this. Every other moved file is at the same name in its folder above, with no
shim.

## Tests

`bash scripts/test_scripts.sh` runs the repository's suite (`scripts/check.sh preflight` runs it too); the graph and
website tests run in Blueprint Pages' "Test the wiki scripts" step, with AutoformBot installed from `autoform/`, as
`python -m unittest scripts.graph.test_sync_wiki` and so on from the root. One file:
`python3 -m unittest discover -s scripts/<folder> -p test_<name>.py`.

The scripts that use AutoformBot import its package, `autoform_cli`, from the checkout's `autoform/`, which
`graph/generate_wiki.py` puts first on `sys.path`; its dependencies come from its locked environment, as the workflows
run the scripts (`uv run --locked --project autoform`), with the site's packages beside it
([Local environment and tests](../docs/infra/website.md#local-environment-and-tests) sets one up).

A module imports its neighbours by name when run as a script or from its folder, and relatively when imported from the
root as `scripts.<folder>.<name>`. One that uses another folder puts that folder on `sys.path` (as
`graph/graph_batch.py` does for `website/` and `landing/`), or imports it relatively (`from ..landing import ...`).
