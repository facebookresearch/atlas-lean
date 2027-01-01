# Connected subcubic WL equivalence is in EXPTIME

The [connected subcubic WL equivalence language](connected-subcubic-wl-equivalence-language.md) belongs to the exponential-time class of the [finite multitape model](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/finite-multitape-word-computations.md): there are a machine of that model and natural numbers $c$ and $d$ such that, on every bit word $w$ of length $L$, the machine halts within $2^{c(L+1)^d}$ steps with output the one-bit word that is true when $w$ is in the language and false otherwise.

## Depends on

- [The connected subcubic WL equivalence language](connected-subcubic-wl-equivalence-language.md)
- [Finite multitape computations with full-tape binary output](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/finite-multitape-word-computations.md)

## Proof depends on

- [Weisfeiler–Leman equivalence in a dimension at least the order is isomorphism](wl-equivalence-in-a-dimension-at-least-the-order-is-isomorphism.md), for the cap on the dimension

## Expansion

A good expansion gives pages to the two steps of the manuscript's proof. The first step has a page with a proof of its own; the second rests on the manuscript alone, and a page added for it needs a settling source of its own, such as a statement of the Lean development. First, the manuscript's cap on the dimension (Lemma 2.2): for graphs $G$ and $H$ of the same positive order $n$ and every $k\ge n$ with $k\ge2$, they are Weisfeiler–Leman equivalent in dimension $k$ exactly when they are isomorphic, so for $n\ge2$ the dimension $k$ can be replaced by $\min\{k,n\}$; this step has the page [Weisfeiler–Leman equivalence in a dimension at least the order is isomorphism](wl-equivalence-in-a-dimension-at-least-the-order-is-isomorphism.md). Second, the manuscript's decision procedure (Proposition 2.3): check the input conditions; accept an input of common order $1$ directly, both graphs being the graph with one vertex; for $n\ge2$, cap the dimension and refine common color labels on the $2n^k$ tuples of the two graphs, comparing the two histograms after each round, until a round splits no class. This happens within $2n^k$ rounds, and for $n\ge2$ and inputs of total bit length $L$ the time is $2^{O(n\log n)}L^{O(1)}$. The formal development implements the decider in the finite multitape model as `subcubic_upper`.

## Sources

- [Comparator statement: `OAI.VariableWL.main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/VariableWL.lean#L125-L126), in the formal development in the openai/math repository at commit fd4aeeb2 (solution: [`OAI.VariableWL.main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/VariableWL/Completeness.lean#L315-L317), whose membership half for this language is [`OAI.VariableWL.Computation.Stack.ExponentialRecipe.subcubic_upper`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/VariableWL/Descriptor.lean#L163-L177)), with the [challenge configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/VariableWL.json) permitting only the axioms propext, Quot.sound and Classical.choice. Public record: [the `VariableWL` row](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L17799-L17835) (Comparator v4.34.0, run of 2026-10-10). This page states the membership half, `InEXPTIME SubWL`, of the second conjunct of `main`'s conclusion.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/133.md)
- OpenAI, ["Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs"](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variable-dimension-Weisfeiler-Leman-equivalence-on-general-and-subcubic-graphs-September-25-2026/paper.pdf), September 25, 2026, Lemma 2.2 and Proposition 2.3 (Section 2). The source is a preprint; no published version is listed.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revisions 3344da59 and fd4aeeb2), which we have not read; we have not checked the statement against a source.
