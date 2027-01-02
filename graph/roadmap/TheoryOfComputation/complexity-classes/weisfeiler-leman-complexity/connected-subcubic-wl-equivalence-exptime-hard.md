# Connected subcubic WL equivalence is EXPTIME-hard

For every language $L$ in the exponential-time class of the [finite multitape model](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/finite-multitape-word-computations.md), there is a polynomial-time many-one reduction in that model from $L$ to the [connected subcubic WL equivalence language](connected-subcubic-wl-equivalence-language.md): there are a machine of the model and natural numbers $c$ and $d$ such that, on every bit word $w$ of length $\ell$, the machine halts within $c(\ell+1)^d$ steps with an output word $v$, and $w$ is in $L$ exactly when $v$ is in the connected subcubic WL equivalence language.

## Depends on

- [The connected subcubic WL equivalence language](connected-subcubic-wl-equivalence-language.md)
- [Finite multitape computations with full-tape binary output](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/finite-multitape-word-computations.md)

## Proof depends on

- [A one-sided stopping rule for the bijective pebble game](../../computational-complexity/descriptive-complexity/finite-model-theory/bijective-pebble-game-stopping-rule.md)
- [Weisfeiler–Leman equivalence](equivalent.md)
- [Input word of two graphs and a dimension](input-word-of-two-graphs-and-a-dimension.md)
- [Length of the adjacency word](length-matrix-word.md)

## Expansion

A good expansion gives pages to the stages of the manuscript's reduction, which rest on the manuscript alone; each page added for them needs a settling source of its own, such as a statement of the Lean development. The manuscript's Lemma 2.4 characterizes Weisfeiler–Leman equivalence in dimension $k\ge2$, for graphs of the same positive order, by a win of Duplicator in the bijective game with $k+1$ pair slots. Its Corollary 3.5 (Section 3) turns a decider for the complement of $L$ into a product circuit and a scalar-image constraint instance that is consistent exactly when $w$ is in $L$. Its Proposition 4.2 (Section 4) gives, when the instance is consistent, compatible offsets for the affine blocks of its compressed form on every set of at most $r+1$ blocks, with families that restrict exactly to one another. Its Proposition 7.1 (Section 7) realizes the blocks by two connected subcubic graphs of the same positive order, and its Proposition 6.1 (Section 6) shows that the instance is then consistent exactly when Duplicator wins on the two graphs with $r+1$ slots, that is, exactly when they are equivalent in dimension $r$. Its Proposition 8.2 (Section 8.2) compiles the graphs in polynomial time, and the proof of its Theorem 1.1 (Section 8.3) outputs them with the dimension $k=r=2(p(m)+2)$ in binary, where $m$ is the length of $w$ and $p$ is a polynomial fixed by the decider. The formal development proves this reduction as `subcubic_hard`.

## Sources

- [Comparator statement: `OAI.VariableWL.main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/VariableWL.lean#L125-L126), in the formal development in the openai/math repository at commit fd4aeeb2 (solution: [`OAI.VariableWL.main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/VariableWL/Completeness.lean#L315-L317), whose hardness half for this language is [`OAI.VariableWL.subcubic_hard`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/VariableWL/Completeness.lean#L309-L314)), with the [challenge configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/VariableWL.json) permitting only the axioms propext, Quot.sound and Classical.choice. Public record: [the `VariableWL` row](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L17799-L17835) (Comparator v4.34.0, run of 2026-10-10). This page states the hardness half of the second conjunct of `main`'s conclusion.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/133.md)
- OpenAI, ["Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs"](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variable-dimension-Weisfeiler-Leman-equivalence-on-general-and-subcubic-graphs-September-25-2026/paper.pdf), September 25, 2026, Lemma 2.4, Corollary 3.5, Propositions 4.2, 6.1, 7.1 and 8.2, and the proof of Theorem 1.1 (Section 8.3). The source is a preprint; no published version is listed.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revisions 3344da59 and fd4aeeb2), which we have not read; we have not checked the statement against a source.
