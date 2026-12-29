# Automatic graphs and regular colorings

Let $\Sigma$ be a finite alphabet. An automatic graph is a directed graph $(L,E)$ with a
regular language $L \subseteq \Sigma^*$ of vertices and an automatic relation
$E \subseteq L \times L$ of edges. Its presentation consists of finite automata for $L$ and
for the padded convolutions of the pairs in $E$.

For a positive integer $k$, a *$k$-regular coloring* assigns each vertex one of the colors
$1,\ldots,k$. The two ends of every edge must have different colors, and for each color the
set of words assigned that color must be a regular language. A graph admitting such an
assignment is *$k$-regular colorable*.

## Depends on

- [Automatic structure](../../../../undecidable-problems/automata-over-data-and-structures/isomorphism-of-automatic-structures/automatic-structure.md)
- [Regular relations](regular-relations.md)

## Proof depends on

None.

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §2, pp. 3–5 (convolution, automatic graphs and colorings), and §4.2, proof of Theorem 4.4, pp. 9–10 (input automata).
