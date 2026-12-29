# Repository scripts

Run these from the repository root. [GitHub CI](../docs/infra/github-ci.md) says
which checks a pull request must pass.

## Check your changes

Run one of these:

```sh
scripts/check.sh preflight   # quick checks, no Lean build
scripts/check.sh build       # builds, then audits the libraries; takes over 16 GB of memory
scripts/check.sh             # both
```

With less memory, put `ATLAS_DECLARATION_COLLISIONS=bounded` before the command. The check for
names declared twice then runs in parts, as in CI for merge groups, instead of loading every
module at once.

By default, every check runs and every failure is reported. To change a run:

- `ATLAS_CHECK_FAIL_FAST=1` stops at the first failing check, as CI does for merge
  groups.
- `ATLAS_AUDIT_WORKERS=N` audits N batches of modules at once. By default, as many
  run as the memory holds at 6 GiB each.

`ATLAS_TOOL_TESTS=skip` is for CI's path selection (`ci_scope.py`), not for local
runs.

## Test a script

Each script's tests sit beside it, in `test_<name>.py`.

```sh
# All the tests that need only the standard library
bash scripts/test_scripts.sh

# One file
python3 -m unittest discover -s scripts/graph -p test_fragments.py

# One file that needs autoform, as most graph tests do
uv run --locked --project autoform python -m unittest scripts.graph.test_sync_wiki
```

## Guides to each folder

- `checks/`: what `check.sh` runs, and the
  [public references](../docs/contributing/working.md#public-references) scan to
  run before each push.
- `graph/`: [maintaining the graph](../docs/graph/maintaining.md) and
  [picking work](../docs/contributing/picking-work.md), whose picker is `autoform task next`.
- `landing/`: the maintainers' tools for [merging pull requests](../docs/infra/merging.md).
- `bump/`: [Lean and Mathlib bumps](../docs/infra/version-bumps.md).

The data files beside these folders are the graph's. Tools and CI read and write
them by path: change them only as [the graph's data](../docs/graph/data.md) and
[maintaining the graph](../docs/graph/maintaining.md) say.

## Temporary shims

`cards.py` and `card_moves.py` here only run their namesakes in `graph/`. Use the
`graph/` paths.
