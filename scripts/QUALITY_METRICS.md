# Source quality measures

`scripts/quality_metrics.py` counts properties of the source text of MathlibExt, CSLibExt,
PhyslibExt and Domains that reviewers of large Lean libraries have found to track
readability and maintenance cost. It reads every committed file, runs no Lean and no model,
and takes about two minutes, so the numbers can be compared commit to commit and pull request
to pull request. It complements the judged indicators, which read a sample of statements for
meaning: [`quality_eval.py`](QUALITY_EVAL.md) (the Tau Ceti yes/no indicators against a Mathlib
control) and [`quality_review.py`](quality_review/RUBRICS.md) (rubric scores).

```bash
# Measures of the four libraries at HEAD, and of the Mathlib commit lake-manifest.json pins.
python3 scripts/quality_metrics.py --out ../quality-metrics/2026-11-27 --mathlib ../mathlib4

# The same, plus what the branch adds since its merge base with origin/main.
python3 scripts/quality_metrics.py --out ../quality-metrics/my-branch --base origin/main --ref HEAD
```

Each run writes `summary.json` (for the control board) and `summary.md` into a new directory.
`--mathlib` needs a mathlib4 Git checkout that holds the pinned commit; its Tactic, Util, Lean,
Testing and Deprecated directories are left out, as in `quality_eval.py`. A file that the lexer
cannot read reliably is listed under `scan_errors` and left out of the counts.

## Measures

| Measure | What is counted | Why |
| --- | --- | --- |
| `have`/`suffices` per theorem | `have` and `suffices` in the proofs of `theorem` and `lemma` declarations, per declaration | An intermediate result stated inside a proof cannot be found, reused or documented. Lean Census reports this as inline claims. |
| Median proof tokens; proofs over 40 and over 100 lines | Tokens and nonblank lines of each theorem's proof: what follows the first `:=` (or `where`) outside brackets, or its match arms (`\| … =>`) when it is defined by pattern matching | A long proof is easier to read as named, documented steps. |
| `simp only` lists of 8 or more | `simp only [...]` and `simp_all only [...]` calls with at least eight items | Usually the expansion of a `simp` call made to save time. It is harder to read and breaks when lemma names change. |
| Technical-debt markers | `erw`, `set_option maxHeartbeats`, `set_option backward.*`, `set_option linter.* false`, `attribute [-instance]`, `local instance`, `with_unfolding_all`, `omit ... in` | Each one hides a problem in one place instead of fixing it where it starts: a slow instance search, a missing lemma, a definition unfolded by force. |
| Code lines repeated in another file | Share of code lines of 40 or more characters, other than `import`, `open` and `set_option` lines, that occur word for word in another file | Copied code instead of a shared lemma. This follows the compression report of lean-quality-indicators. |
| Private declarations; documented public declarations | Declarations that are private, whether written `private` or by module visibility (in a `module` file, outside every `public section` and not written `public`); public theorems, definitions and types with a `/--` docstring | A useful private helper is hidden from reuse. An undocumented public one makes readers guess what it is for. |

Explicit unfoldings of a definition outside its own file (a proof that depends on how a
definition is implemented instead of on its API) are measured best by `def_unfolds.py` from
lean-quality-indicators, added there in `9c875472`, after the revision `quality_eval.py` pins.
Its `ilean` backend reads Lean's own name resolution from a build, such as the one
`scripts/get_build.sh` fetches; a lexical count confuses local hypotheses with definitions of
the same name, so this tool does not make one.

The change report (`--base`) compares each library file the branch changes with its state at
the merge base with `--base`, so what the base changed after the branch point is not charged to
the branch, and a renamed file is compared with its old path. It lists, per file, what the
branch adds of the proofs over 40 and over 100 lines, the long `simp only` lists, the
`have`/`suffices` claims and each debt marker, and the documented public declarations it
removes. A documented declaration that the branch adds again in another file counts as moved,
not removed. `--base` needs the history back to the merge base: in a shallow clone, fetch it
first (for example `git fetch --unshallow`). Removing a documented declaration is welcome
when nothing uses it or a dependency already has it. It is a regression when the declaration is
inlined into its caller. The report lists both kinds, so a reviewer can tell them apart, for
example by whether the same file gains claims or a long proof.

## Where the measures come from

They come from the history of the
[riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) repository:
about 9,700 pull requests in a week, with the maintainers' reviews, reversals and
`AGENTS.md`.

- **Removing documented steps.** Inlining single-use lemmas made proofs shorter and removed
  documented declarations. The maintainers closed the 125 open pull requests that did this and
  restored the 154 lemmas already merged, because "a named lemma still tells the reader what
  that step proves".
- **Expanding automation.** Speed-up pull requests added 373 of the 380 long `simp only` lists
  that appeared on `main` in two days. Review did not catch them: pull requests that added one
  were closed or sent back as often as the rest. The repository's guidance now lists, among the
  changes it does not want, "Replacing `simp` with a long `simp only [...]` list, or expanding a
  tactic into many hand-written steps, to save a second or a few lines". A measure of the whole
  tree shows the drift, which one pull request at a time does not.
- **Workarounds.** Half of the items in that guidance's list of repeated mistakes are workarounds
  of this kind: `set_option backward`, `attribute [-instance]`, `local instance` shortcuts,
  `omit ... in` and custom replacements for `exact`. Removing them at their source cut `erw`
  from 168 to 34 and `set_option backward` from 33 to 1.

The judged indicators cover what these counts cannot: whether a hypothesis can be deleted,
whether a declaration duplicates Mathlib, and whether a definition parallels one in a
dependency.

## Reading the numbers

The counts are lexical (see the limits in `source_diagnostics.py`): they describe the source
text, not the elaborated terms, and a declaration the scanner does not recognise is not
counted. Compare a library with itself over time, and with the pinned Mathlib. Never add the
measures up into one score. A count is a reason to look, not a finding: a long proof can be
the clearest one, and an `omit ... in` can be exactly what a section needs. None of them gates a
merge. They are also easy to game, for example by splitting a proof into unnamed pieces, so
read them together with the judged indicators.
