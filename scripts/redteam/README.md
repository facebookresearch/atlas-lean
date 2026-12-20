# Red-team sweep

The sweep audits and repairs ATLAS code using eight categories. The [round instructions](upstream/commands/redteam.md) and [checklist and A1/A2 prompts](upstream/skills/mathlib-quality/references/tauceti-redteam.md) come unchanged from [`CBirkbeck/mathlib-quality` at `19f70887b0fdd0a7035aae793a08251fbafd8abd`](https://github.com/CBirkbeck/mathlib-quality/tree/19f70887b0fdd0a7035aae793a08251fbafd8abd) ([MIT licence](upstream/LICENSE)). The [ATLAS skill](../../.agents/skills/atlas-redteam/SKILL.md) sets the source roots and uses local or private claims and evidence. Repairs go through ordinary ATLAS PRs. Upstream's `review_site.py` and its publication code are not included. The Python runner is an ATLAS port; only the linked round instructions, audit reference and license are copied unchanged. No CI schedule, Control Board change or inference runs automatically.

## Run one round

1. Use a dedicated ATLAS audit checkout whose `origin` points to the canonical repository. Keep the reviewed integration available in a separate tools checkout if the audit will switch refs. Set up Python 3, Git, `gh` read access for live queue and PR state, Lean and Lean LSP at ATLAS's dependency pins, and access to the configured model. Use a warm pinned build or the scoped `lake --no-cache build <module>` fallback when a cache download stalls; do not bypass an access denial.
2. To inspect the queue without claims or GitHub reads, run `python3 scripts/redteam/upstream/scripts/redteam.py --repo /path/to/audit next --offline --json` from the tools checkout. This is not a live selection or an audit. In a live round, `next` checks all open PR and changed-file pages. If GitHub omits a file list, it compares the exact PR commits using Git; if it cannot verify the paths or the base or head changes while paging, it stops and names the blocking PR. It skips active leases, not expired ones. Acquisition still checks the exact ref atomically. By default linked worktrees share claims through the checkout's Git common directory. Across independent clones, use the same explicit **private** `--remote` for `next`, `claim acquire`, `renew` and `release`. The claim command refuses the public ATLAS repository as a destination.
3. In the agent session, invoke `/atlas-redteam --only hunt --under library/MathlibExt/` and give it the exact audit checkout. `--under` selects files, not audit categories. Astra at `max` is the default. To use the model exercised in the ATLAS pilot, add `--model gpt-6.2-sol`; both passes use the selected model and no fallback is attempted. A full round follows upstream's maintenance → ship → hunt order. Invoke it again for another round; nothing schedules itself.

Run `astra` through the Codex CLI only in an isolated machine or container where no secret except its single Codex login is reachable. Codex `read-only` does not prevent file reads. Prefer a tool-free, prompt-only reviewer if available. Do not switch models or logins on failure or a usage limit, and ignore upstream's `REDTEAM_CODEX_HOMES` instructions.

The evidence ledger defaults to `~/.atlas-redteam`. To share it across hosts, use dedicated clones on the same branch of an authorised private Git repository. Set `REDTEAM_LEDGER` to your clone and `REDTEAM_LEDGER_ENDPOINT` to its exact effective `origin` URL (fetch and push must match). Updates only fast-forward that branch; a concurrent or failed push leaves local evidence intact and stops the round so you can reconcile it, rather than replaying a stale transition. Never make the evidence or lease repository public. `next --offline` still reads a configured Git ledger; use a local-only ledger for a network-free queue check. Back up local-only evidence before releasing the node.

## Recover or ship a finding

Set `RT` to the absolute path to `upstream/scripts/redteam.py` in the tools checkout. From the audit checkout, use the same revision for the claim, inventory and audit. Keep the inventory's `main`, `blob` and row keys unchanged. The audit checkout must be clean at a commit on refreshed canonical `origin/main`, with the manifest-pinned dependencies checked out cleanly. Do not use a PR head. Lake verifies or rebuilds the module and its imports with the target's actual build options; the inventory reads declaration ranges from that build. If any of those checks fail, the runner cannot record a completed audit. Use this only for trusted source in a dedicated checkout with no concurrent checkout or build changes.

```sh
revision=$(git rev-parse origin/main)
file=library/MathlibExt/path/Module.lean
audit_file=$(mktemp)
python3 "$RT" claim acquire "$file" --ref "$revision"
python3 "$RT" inventory "$file" --ref "$revision" > "$audit_file"
# Fill only verdicts backed by the audit. For a partial checkpoint, omit unchecked cells.
python3 "$RT" checkpoint save "@$audit_file" --ref "$revision"
python3 "$RT" checkpoint load "$file" --ref "$revision"
python3 "$RT" audit "@$audit_file" --ref "$revision"
```

A checkpoint is the same `file` / `matrix` shape as an audit, but missing cells are allowed. Save cumulative evidence and findings before interruption. A successor first claims the file, then loads the latest checkpoint for the **same commit**. A checkpoint never counts as coverage and never clears the queue. `audit` still requires the original full matrix.

Shipping follows [ATLAS contribution and review rules](../../docs/contributing/working.md). Re-probe on current `main`, group one repair topic, and check the changed modules, callers and affected graph pages. Then follow the [skill's R5 publishing rules](../../.agents/skills/atlas-redteam/SKILL.md#atlas-red-team-round): each PR needs explicit authorisation, a new branch on the operator's fork, and the normal ATLAS gates. Use the upstream `redteam:v1` marker in its body. The `owner` is the output of `whoami`; list exactly the confirmed finding IDs fixed by that PR. From the exact repair head, run `python3 "$RT" track-pr <number> <finding-id> ...`. It checks the authenticating `gh` author, marker, finding ownership and exact head and records `pr-open` privately; it cannot open, approve or merge a PR. After a push, recheck the evidence and track the newly verified head. `sync` records a merge or a matching `Squashes #… at …` entry on refreshed `origin/main` only for the registered head. An unexplained closure or untracked head stays unresolved until checked. The audit does not bypass [independent review or maintainer batch landing](../../docs/infra/merging.md).

Run the fixture suite with `python3 -m unittest discover -s scripts/redteam -v`. Set `ATLAS_REDTEAM_TEST_LEAN` to the absolute path of the pinned Lean executable to run the inventory fixtures with Lean rather than the offline stub.
