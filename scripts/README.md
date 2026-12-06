# Repository scripts

Run `scripts/check.sh` from the repository root. With no argument it performs
the deterministic preflight checks, enforces the library trust and dependency
policies, and builds `MathlibExt`, `CSLibExt`, `PhyslibExt`, `Domains`, `WantedExt`,
`MathlibExtTest`, `CSLibExtTest`, `PhyslibExtTest`, and `DomainsTest`.

Use `scripts/check.sh preflight` for the fast structure and shell checks, or
`scripts/check.sh build` to build the libraries and inspect compiler diagnostics,
axiom dependencies, unsafe declarations, direct imports, and library layering.
The build checks also import every module of the nine libraries that the compiled audit
checks into one environment, running their initializers
(`scripts/check_declaration_collisions.sh`); the blueprint's dependency dump imports
every module of `MathlibExt`, `CSLibExt`, `PhyslibExt`, `Domains`, and `WantedExt`
without running initializers. Both take their module list from
`scripts/list_v2_modules.sh`. Two modules that never import each other each build on
their own even when they declare the same name; when Lean refuses to load them
together, this check fails and prints Lean's error. Keep one declaration and import its
module where the other was used, or make a declaration that only its own test file uses
`private`. The check also rejects a module whose directory or file name is not a Lean
identifier, since Lean tools cannot import such a module by name, and a source path that
Git tracks but the audit's directory walk does not find, or the reverse.
The build checks run in this order: the build with its compiler diagnostics, this
collision check, then the compiled audit of trust and dependency policies, which takes
longer than the collision check. Every check runs and every failure is reported, unless
`ATLAS_CHECK_FAIL_FAST=1`, which CI sets for merge groups: `scripts/check.sh` then stops
at the first failing check.
With `ATLAS_TOOL_TESTS=skip`, `scripts/test_scripts.sh` leaves out the tool test suites at
its end, whose tests read only scripts, workflows and the pins. CI sets it only on a pull request
whose every changed path is graph data, documentation, a Lean file of the nine libraries or under
`provenance/` (`scripts/ci_scope.py`); every other run, merge groups and pushes included, runs
them.
The compiled audit runs its batches in parallel, as many as the available memory
holds at 6 GiB each; on a shared machine, `ATLAS_AUDIT_WORKERS=N` sets the count
(`1` runs them one after another).
Preflight also validates the semantic Lake target graph so the archived `v1/`
package cannot enter the root build through a glob, dependency, or extra target.
The approved `theorem_wanted` and `def_wanted` source forms are enforced in
review using `REVIEWING.md` and the pull request checklist.

For a read-only source/report inventory of the archived v1 books, see
[`INVENTORY.md`](INVENTORY.md). It records historical metadata and source
identity without scanning or compiling Lean.

For AlgebraNotes' compact, non-accepted migration ledger and identity validator,
see [`blueprint/migrations/README.md`](../blueprint/migrations/README.md).

For the regular quality review, which scores a sample of public statements on faithfulness,
tactics, Mathlib conventions and code quality with an LLM judge, see
[`quality_review/RUBRICS.md`](quality_review/RUBRICS.md) and `scripts/quality_review.py --help`.
The judge is fixed to GPT-6.2 Sol, with no fallback. Run it on Linux with Codex CLI
and access to `gpt-6.2-sol`. It checks the source-only shell sandbox before judging.
`cost_usd` is `null` because the CLI does not report a dollar amount. Keep the first
Sol run separate from earlier Sonnet runs when comparing scores over time.
Its tests run in preflight; repository CI never calls the judge.

`scripts/llm_metrics.py` is the self-contained successor of both scripts, one subcommand per metric:
`llm_metrics.py statement-quality ...` (as `quality_review.py`) and `llm_metrics.py tau-ceti prepare|judge|report ...`
(as `quality_eval.py`), with the same options, judges and outputs. It imports neither script. Both scripts stay
until the switch; until then, make a change to a metric in both places.

For the reproducible, opt-in Tau Ceti quality evaluation of maintained Atlas
libraries, see [`QUALITY_EVAL.md`](QUALITY_EVAL.md). Its deterministic tests run
in preflight; model inference is never launched by repository CI.

For the pull-request pipeline health report (where pull requests wait, why throughput
moved, the merge queue, review and queueing capacity, the ready tasks' runway and CI), see
[`pipeline_health.md`](pipeline_health.md). It reads GitHub and the published task lists,
or replays a saved snapshot offline; its tests need no network.

For the Formal-Math sync manifest, its offline checker (run by preflight on
files synced from Formal-Math), the divergence helper and the refresh script, see
[`provenance/README.md`](../provenance/README.md).

For a pull request that conflicts with `main` only in bookkeeping files, `remerge_bookkeeping.py` merges `main` into
its head in a temporary worktree and resolves those files mechanically. It merges the Formal-Math ledger row by row,
keyed by path, with the checker's own functions (a row both sides changed follows `scripts/bump/bump_branch.py`'s
rule, and is recorded again with `--record-divergence`), `blueprint/links/*.jsonl` row by row, keyed by article id,
and the placements of `scripts/taxonomy.json` keyed by module; it regenerates `scripts/wiki-sync.json` with the
scoped sync and lists the head's items on conflicting folder pages, each in its own section, with the sync's own
helpers (these two need Autoform). It refuses any other conflict, and does nothing when the head merges into `main`
cleanly. Run from an up-to-date checkout of `main` (never from the pull request's branch, as for
`scripts/queue/preflight.py`), it never runs the head's code. As a guard against a stale or wrong checkout, it
refuses when its own code differs from `main`'s: before it imports anything of its folder, it compares that folder,
`scripts/`, with `main`'s at `--main`, and refuses when a file differs, is missing or is extra (untracked files of
`__pycache__` folders aside, as it reads no cached bytecode). A branch's own copy of this script is the head's code
and is not bound by that guard. Every script it runs on the merge (the checker's `--record-divergence` and
`--retire`, `sync_wiki.py` and the checks) is `main`'s, at the commit `--main` names, copied out of Git into a
folder of its own and run on the worktree as data, in a scrubbed environment (no token, credential helper, askpass,
SSH agent or proxy setting, a PATH with no folder of the worktree, an empty home, and a Git that reaches no
network). No Git command on the worktree, its own or a child's, runs a hook, filter, LFS or submodule. It refuses a
head that changes any file it runs, `mkdocs.yml` included, or any `.gitattributes`, `.lfsconfig` or `.gitmodules`.
Its checks are `main`'s ledger check against `main`, move-ledger check and taxonomy tests, and `autoform check`; it
runs neither `scripts/check.sh` nor the build, which CI runs on the pushed head, and it never pushes. Give it the
commit that was approved:

```sh
git fetch origin main +pull/<number>/head:pr-<number>   # again after any push to the pull request
python3 scripts/remerge_bookkeeping.py --head <approved commit> --proof proof.json   # dry run
python3 scripts/remerge_bookkeeping.py --head <approved commit> --commit --branch remerge/pr-<number>
```

`--proof` writes the mechanical proof: the merge differs from Git's own merge of the head and `main` only in the
resolved files, all of them bookkeeping files; the ledger keeps every row of both sides, and the links files and the
taxonomy keep every row and entry that neither side removed. Pushed, the merge is a new head: it needs the approval
that CONTRIBUTING.md (How PRs merge) requires of any head, and the proof file is the evidence for that review. The
exit status is 0 when resolved, 2 when refused, 3 when there is no conflict and 4 when a check failed; see
`scripts/remerge_bookkeeping.py --help`.

For opt-in import optimization, see [`import_optimizer/README.md`](import_optimizer/README.md).
The inventory generator and optimizer use the pinned Lean tools, compile isolated
candidates, and compare owned declarations before saving patches. They never apply
those patches to library sources. Python regressions run in preflight; native
optimization and its smoke test are explicit commands, not CI-wide import rewrites.

## Linter checks

`.github/workflows/linters.yml` (`mathlib linters`) reports Mathlib's linters on the code a pull
request adds, so code already on `main` never shows up. It builds the changed Lean files of the
five production libraries once (`scripts/lean_changes.py build --base <ref>`), then runs:

- `scripts/check_syntax_linters.py`: the warnings of Mathlib's standard linter set, which
  `lakefile.toml` turns on, on added lines, read from the build with `lake lint`;
- `scripts/check_env_linters.py`: environment-linter findings on the declarations the change adds,
  from `scripts/lint_declarations.lean`. That script runs the default linters of `#lint`, as
  `runLinter` does, and four more: `docBlameThm` (a public theorem without a docstring),
  `explicitVarsOfIff` (variables on both sides of an `↔` that should be implicit, in public
  declarations), `duplicateStatement` (a theorem whose statement another theorem of Atlas, Mathlib
  or their dependencies already proves, up to binder names and a renaming of universes, plain
  aliases aside; it searches the changed modules and what they import) and `rootNamespace` (a
  public declaration outside any namespace, which a later Mathlib name could collide with).
  `@[nolint <linter>]` turns one of Batteries' or Mathlib's linters off for a declaration. Lean
  does not know the two Atlas ones when it builds a file, so for them an entry
  `["<linter>", "<declaration>"]` in `scripts/nolints.json`, which `runLinter` reads too, does
  instead. The entry names one declaration by its full name, a private one by its private name
  (`_private.<Module>.0.<name>`), and a pull request that changes the file has the driver read it,
  as the lint does (`lake env lean --run scripts/lint_declarations.lean --check-nolints`). A
  declaration counts as added when the change adds the line that declares it, below its docstring
  and attributes, and no declaration of that name is in the changed files at the base (for a
  private declaration, in its own file: in a `module` file that includes the declarations outside a
  `public section` that are not marked `public`, the `where` and `let rec` helpers of a declaration
  that does not expose its body, and those of an instance), so documenting, tagging, editing or
  moving an existing declaration does not report it. A `theorem_wanted` or `def_wanted` statement
  is not the declaration that proves it, so a proof's findings are reported;
- `scripts/check_text_linters.py`: Mathlib's `lint-style` errors on added lines, and the module
  names of added or renamed files.

Each takes `--base <ref>` and exits 1 on a finding, 0 with `--report-only` (as CI runs them), and 2
when it cannot run. `scripts/linters_self_test.py` runs all three on a probe module; CI runs it
when a pull request changes them, `lean-toolchain` or `lake-manifest.json`, so that a bump that
changes what the tools print shows up on the bump itself. A changed file whose module Lean writes
with «», such as `New-Name.lean` (by Lean's identifier rule, `Système.lean` needs none), is built
and linted under that name; Mathlib's lint-style cannot read such a file, so the text check reports
its name instead. In GitHub Actions, the tool output and paths that the checks print are kept from
reading as workflow commands: a line that starts with `::` gets `: :`, and `##[` becomes `## [`.
