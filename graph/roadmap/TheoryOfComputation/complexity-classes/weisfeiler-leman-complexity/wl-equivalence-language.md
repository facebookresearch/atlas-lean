# The variable-dimension Weisfeiler–Leman equivalence language

The language consists of the bit words $\langle G, H, k\rangle$, the
[codes](wl-pair-encoding.md) of [finite simple graphs](graph.md) $G$ and $H$ and a natural number
$k \ge 2$, such that $G$ and $H$ are [$k$-dimensional Weisfeiler–Leman equivalent](equivalent.md).
For $k \ge 2$ this means that at every round $s$ the multisets of round-$s$ colors of all ordered
$k$-tuples of vertices of $G$ and of $H$ agree, repeated vertices included, under the following
refinement, whose colors do not depend on the graph. At round $0$ a tuple $v = (v_1, \ldots, v_k)$
gets the two tables $(i, j) \mapsto [v_i = v_j]$ and
$(i, j) \mapsto [v_i \text{ is adjacent to } v_j]$. At round $s + 1$ it gets its round-$s$ color
together with the multiset, over all vertices $z$, of the vector whose $i$-th entry is the round-$s$
color of $v$ with its $i$-th entry replaced by $z$.

The graphs are uncolored; they need not have the same order or be connected. Every other bit word
is outside the language: a word that is no code $\langle G, H, k\rangle$, and the code of a triple
with $k \le 1$ or with $G$ and $H$ not $k$-dimensional Weisfeiler–Leman equivalent.

## Depends on

- [Binary codes of graph pairs and dimensions](wl-pair-encoding.md)
- [Weisfeiler–Leman equivalence](equivalent.md)
- [Finite simple graphs on `Fin n`](graph.md)

## Sources

- [The refinement, the histograms, the equivalence and the language `WL`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VariableWL.lean#L78-L114).
- OpenAI, "Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs", preprint, September 25, 2026, Section 1, p. 2 (the language WL-Equiv), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variable-dimension-Weisfeiler-Leman-equivalence-on-general-and-subcubic-graphs-September-25-2026/paper.pdf>.
