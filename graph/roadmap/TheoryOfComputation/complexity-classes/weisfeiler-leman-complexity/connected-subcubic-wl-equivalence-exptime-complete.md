# Connected subcubic WL equivalence is EXPTIME-complete

The [connected subcubic WL equivalence language](connected-subcubic-wl-equivalence-language.md) is complete for the exponential-time class of the [finite multitape model](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/finite-multitape-word-computations.md) under polynomial-time many-one reductions in that model: it belongs to the exponential-time class, and every language of that class has a polynomial-time many-one reduction to it.

## Depends on

- [The connected subcubic WL equivalence language](connected-subcubic-wl-equivalence-language.md)
- [Finite multitape computations with full-tape binary output](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/finite-multitape-word-computations.md)

## Proof depends on

- [Connected subcubic WL equivalence is in EXPTIME](connected-subcubic-wl-equivalence-in-exptime.md)
- [Connected subcubic WL equivalence is EXPTIME-hard](connected-subcubic-wl-equivalence-exptime-hard.md)

## Proof

Completeness for the exponential-time class means membership in the class together with a polynomial-time many-one reduction from every language of the class. The first page above gives the membership and the second the reductions.

## Sources

- [Comparator statement: `OAI.VariableWL.main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/VariableWL.lean#L125-L126), in the formal development in the openai/math repository at commit fd4aeeb2 (solution: [`OAI.VariableWL.main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/VariableWL/Completeness.lean#L315-L317)), with the [challenge configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/VariableWL.json) permitting only the axioms propext, Quot.sound and Classical.choice. Public record: [the `VariableWL` row](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L17799-L17835) (Comparator v4.34.0, run of 2026-10-10). This page states the second conjunct of `main`'s conclusion, `EXPTIMEComplete SubWL`.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/133.md)
- OpenAI, ["Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs"](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variable-dimension-Weisfeiler-Leman-equivalence-on-general-and-subcubic-graphs-September-25-2026/paper.pdf), September 25, 2026, abstract and Theorem 1.1 (Section 1). The source is a preprint; no published version is listed.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revisions 3344da59 and fd4aeeb2), which we have not read; we have not checked the statement against a source.
