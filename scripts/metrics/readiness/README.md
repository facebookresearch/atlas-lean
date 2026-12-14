# Landmark benchmark readiness

`scripts/metrics/llm_metrics.py readiness` measures how far the ATLAS stack is from formalizing a fixed benchmark of 89
target theorems, each with a proof that has been published or posted as a preprint ([`targets.json`](targets.json));
`targets.json` records each target's source kind, date and status. It feeds the Coverage section of the Atlas
control board. For each theorem, an LLM judge rates, on [`RUBRIC.md`](RUBRIC.md) (`atlas-readiness-v2`):

- `statement`: whether the exact statement can already be written (`native`, `wrapper`, `new_model`);
- `effort`: the new Lean needed to formalize the target's proof in the current stack (`existing` = already formalized,
  `small` under ~1k lines, `project` ~1k–10k, `major` ~10k–50k, `program` over ~50k);
- `outside`: formalizations outside the stack (`exact_lean`, `related_lean`, `other_prover`, `none_found`);

with a confidence, four short explanations and pinned citations. Ratings are AI-agent estimates, not measurements:
nothing is built, run or timed.

Each target has an id, a title, a `kind` (the curators' grouping: Flagship, Scoped, Specialist or Reconstructed;
it does not affect the rating), a `status`, an exact scope and its public reference sources, if any. Thirteen
targets (marked `"scope_public": false`) take their exact endpoint from proof notes or a dependency ledger that
are not public: their title and scope describe that endpoint without stating it in full, so their ratings cannot
be fully reproduced from this repository. Judges are told so and say in `statement_gap` what they assumed.

`status` says what the target's proof rests on: `refereed (venue, year)`, `preprint (arXiv id vN, date)`,
`announcement (date, URL)`, or, for the few other primary sources, `book (...)`, `thesis (...)`, `Lean proof (...)` or
`certified (certifier, date, ...)`, which attributes a named party's certification of a Lean library pinned by commit
and archive hash. It ends with `; not independently checked` wherever there is neither a refereed publication, nor a
`certified (certifier, date, ...)` status naming its certifier and date, nor a complete Lean proof of the endpoint in
this repository checked by our RE lane.

## Claimed proofs, not independently checked

[`claimed.json`](claimed.json) lists theorems whose claimed proofs have been neither refereed nor independently
checked, with each claim's source kind, date and attribution: for now, the rational Hodge conjecture for complex CM
abelian varieties (a preprint by OpenAI of 6 Oct 2026). They are not part of the benchmark: `readiness` never reads
that file, judges them or counts them.

## Run

Requirements: Python 3.11+, Git, checkouts of Mathlib, CSLib and Physlib at the commits `lake-manifest.json` pins,
and, for `judge` and `review` only, an authenticated Claude Code CLI. Keep runs outside the checkout, and turn
off CLI auto-updates during a run (for example `DISABLE_AUTOUPDATER=1`): a label records the CLI version, and a
new version mid-run makes the label unusable.

`judge` and `review` send repository content (the frozen sources, the targets and the previous score) to the LLM
provider your Claude Code CLI uses. Run them only on your own machine and with your own account, never with
employer or other credentials. With `--web`, the sessions also read web pages, so treat their output as untrusted.

```bash
python3 scripts/metrics/llm_metrics.py readiness prepare --run-dir ../readiness/2026-12-09 \
  --mathlib ../mathlib4 --cslib ../cslib --physlib ../physlib --previous ../readiness/last/scores.json
python3 scripts/metrics/llm_metrics.py readiness judge  --run-dir ../readiness/2026-12-09 --label opus
python3 scripts/metrics/llm_metrics.py readiness review --run-dir ../readiness/2026-12-09 --label opus
python3 scripts/metrics/llm_metrics.py readiness report --run-dir ../readiness/2026-12-09 --label opus --require-complete
```

- `prepare` freezes the committed ATLAS sources (MathlibExt, CSLibExt, PhyslibExt, Domains, WantedExt and, at older
  commits, the legacy Atlas and v1 trees, plus the package files) and the three pinned dependencies, copies the
  rubric, the targets and the previous score into the run, and freezes this script as `runner/preparer.py`. With
  `--previous`, it also lists the ATLAS paths changed since the previous score's commit in `source/CHANGES.txt`. It
  makes no model call. When the pins equal the previous score's, skip `judge` and `review` and run `report
  --reuse-previous`, which carries the previous ratings forward as a successful check.
- `judge` rates each target in a fresh session (default `claude-opus-5-5` at `max` effort). The session sees the
  target, the previous score's row for it (if any) and the pins. Its working directory is the frozen `source/`;
  its tools are Read, Grep and Glob there. WebFetch and WebSearch, which serve only the outside screen, are off by
  default: `--web` adds them. Without them the judge keeps the previous outside rating unless the frozen sources
  show it is wrong, and in a new series (no `--previous`) it rates outside from the frozen sources alone. Give
  `judge`, `review` and every rerun of a label the same `--web` setting; `review` refuses a different one.
  Sessions run with `--permission-mode dontAsk`, which keeps Read, Grep and Glob inside the working directory;
  with `--web`, only the two web tools are pre-approved (`--allowedTools`). Rerun the same command to resume.
  `--targets 1,5` judges a subset.
- `review` runs a separate session for every target whose `statement`, `effort` or `outside` rating moved from the
  previous score. An accepted move keeps its reason as `change_note`; a rejected move is replaced by the reviewer's
  corrected row, which keeps the previous ratings.
- `report` checks every saved answer again, against its transcript, and writes `reports/<label>/scores.json`
  and, when the run is complete, `reports/<label>/board-line.json`. It makes no model call.

A run is finished by the script that prepared it: if `llm_metrics.py` changed since, use
`python3 -I <run>/runner/preparer.py readiness judge|review|report ...`. A label fixes the model, effort, CLI
version, tools, budget and runner; changing any of them needs a new label. There is no model fallback, and a
previous score from another judge model or effort cannot seed a run (prepare without `--previous` to start a new
series). Defaults: one hour and 20 API-equivalent dollars per attempt, two retries, six parallel sessions.
Every attempt keeps its transcript (`NN.attempt-K.transcript.jsonl`, numbered across reruns) and a line in
`NN.attempts.jsonl` with its outcome and cost.
`--claude-arg=VALUE` passes a launcher flag (for example one that enables internet access) before `-p`.

## Checks

- An answer counts only if it matches the row schema, every label is known, each explanation has at least 16
  characters, `existing` comes with `native`, and there are one to six plain http(s) links.
- Every GitHub file link (blob, tree, blame or raw, on `github.com`, `www.github.com` or
  `raw.githubusercontent.com`) into ATLAS, Mathlib, CSLib or Physlib, under its current or a former name or the
  URL in `lake-manifest.json`, must use the frozen commit and name a file or directory present in the frozen
  sources; a `#L10-L42` or `#L10C1-L42C5` anchor must lie inside the file. Links that read stack sources some
  other way (the API documentation of the latest Mathlib or Physlib, GitHub's contents API, the jsDelivr mirror,
  Loogle) are rejected. A `native` statement or an `existing` proof needs at least one pinned stack link with a
  line range.
- The session's transcript must show the requested model and CLI version, the frozen `source/` as working
  directory, only the permitted tools, file reads and searches inside `source/`, no web fetch of stack sources
  through the routes above (a best-effort check: it cannot know every mirror), no granted directory that overlaps
  the run, and no malformed event line. A failed check discards the attempt;
  the next attempt is a fresh session told the reason.
- `report` and every rerun re-check each saved answer: its transcript must be unchanged (digest), pass the same
  checks against the run directory it was recorded in (so a finished run can be moved), and end with that answer. A review is bound to digests of the whole previous and new rows, so a
  judgment that changes after its review needs a new review. `--reuse-previous` re-checks the reused rows too.
- `prepare` records digests of each frozen tree, of `CHANGES.txt` and of the protocol files; `judge`, `review`
  and `report` refuse a run whose sources, protocol or runner changed, or whose `source/` holds anything else.

These checks bind answers to the sources. They do not show that an estimate is right: the change review is the
check on judgment, and confidence labels say how strong the evidence is.

## Outputs

`scores.json` (`atlas-readiness-scores/1`): `status`, `rubric`, `model`, `effort`, `cli_version`, `web`,
`checked_at`, `key` (the ATLAS, Mathlib, CSLib and Physlib commits and the Lean toolchain), `previous` (the previous
score's key), `summary` (counts per label), `reused_unchanged_pin`, `cost_usd` (API-equivalent dollars of every
attempt, judge and review, as the CLI reports them), `attempts`, `attempts_without_cost` (timed-out attempts
report none) and `rows`, one per target with `n`, `id`, `title`, the ratings, explanations, links and optional
`outside_note` and `change_note`. It is the next run's `--previous`.

`board-line.json` is the run's one-line summary for the Atlas control board: `status`, `t`, `day`, the pins,
`rubric`, `model`, `effort_level`, `theorems`, `summary`, `reused_unchanged_pin`, `cost_usd` and
`attempts_without_cost` (when it is not zero, `cost_usd` is a lower bound). The board shows
these lines and builds its theorem page from `scores.json`.

Do not commit run directories or transcripts. CI runs only the deterministic tests, which use a fake CLI:

```bash
python3 -m unittest discover -s scripts/metrics -p test_llm_metrics_readiness.py -v
```
