# Weisfeiler–Leman equivalence in a dimension at least the order is isomorphism

Let $G$ and $H$ be [finite simple graphs](graph.md) with the same number $n\ge1$ of vertices, and let $k$ be a natural number with $k\ge2$ and $k\ge n$. Then $G$ and $H$ are [Weisfeiler–Leman equivalent](equivalent.md) in dimension $k$ if and only if they are isomorphic. Equality of the [tuple histograms](tuple-histogram.md) at round $0$ already implies that they are isomorphic.

Consequently, if $n\ge2$, then for every $k\ge2$ the graphs $G$ and $H$ are equivalent in dimension $k$ if and only if they are equivalent in dimension $\min\{k,n\}$.

## Depends on

- [Finite simple graphs on `Fin n`](graph.md)
- [Weisfeiler–Leman equivalence](equivalent.md)
- [Tuple histogram](tuple-histogram.md)
- [`k`-dimensional Weisfeiler–Leman tuple coloring](tuple-color-2.md)

## Proof depends on

None.

## Expansion

A good expansion separates the invariance of the tuple colors under an isomorphism, at every round, from the reconstruction of an isomorphism from one tuple that lists all vertices.

## Sources

- The statement is Lemma 2.2 of the manuscript cited on the page on [the connected subcubic language in exponential time](connected-subcubic-wl-equivalence-in-exptime.md) (not read; unverified); the proof given with this page is derived here.
