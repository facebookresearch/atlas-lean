# The connected subcubic WL equivalence language

The connected subcubic WL equivalence language is the set of bit words $w$ for which there are [finite simple graphs](graph.md) $G$ and $H$ and a natural number $k$ such that:

- $w$ is the [input word of $(G,H,k)$](input-word-of-two-graphs-and-a-dimension.md);
- $k\ge2$;
- $G$ and $H$ have the same number of vertices, and this number is positive;
- $G$ and $H$ are connected, that is, any two vertices of the same graph are joined by a path, and both are [subcubic](subcubic-graphs.md);
- $G$ and $H$ are [Weisfeiler–Leman equivalent](equivalent.md) in dimension $k$: for every round $s\ge0$, the [tuple histograms](tuple-histogram.md) of $G$ and $H$ at round $s$, the multisets of the round-$s$ [$k$-dimensional Weisfeiler–Leman tuple colors](tuple-color-2.md) of all ordered $k$-tuples of vertices, are equal.

Every other bit word, including a word that is the input word of no triple, is outside the language. The tuple colors are exact recursive values, so colors of the two graphs are compared directly: at round $0$ a tuple records which of its entries are equal and which are adjacent, and at each later round it records its previous color together with the multiset, over all vertices $z$, of the whole vector of previous colors obtained by replacing each coordinate in turn by $z$.

## Depends on

- [Finite simple graphs on `Fin n`](graph.md)
- [Input word of two graphs and a dimension](input-word-of-two-graphs-and-a-dimension.md)
- [Subcubic graphs](subcubic-graphs.md)
- [Weisfeiler–Leman equivalence](equivalent.md)
- [Tuple histogram](tuple-histogram.md)
- [`k`-dimensional Weisfeiler–Leman tuple coloring](tuple-color-2.md)

## Sources

- [The language `SubWL`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VariableWL.lean#L120-L123), with [the refinement and its equivalence `Color`, `color`, `histogram` and `Equivalent`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VariableWL.lean#L84-L99), in the challenge statement of the openai/math formal development. Connectivity is Mathlib's `SimpleGraph.Connected`, which requires at least one vertex.
- OpenAI, ["Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs"](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variable-dimension-Weisfeiler-Leman-equivalence-on-general-and-subcubic-graphs-September-25-2026/paper.pdf), September 25, 2026, Section 1 (the language Subcubic-WL-Equiv) and Definition 2.1. The source is a preprint; no published version is listed.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
