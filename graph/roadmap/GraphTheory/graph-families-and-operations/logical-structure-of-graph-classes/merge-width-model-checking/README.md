# First-order model checking on bounded merge-width

Fix a first-order graph sentence of quantifier rank $q$ and a width bound $w$. With the radius $r=2\rho(1,q)$ of [Cubic-time model checking from a witness](cubic-model-checking.md), given a graph $G$ **and** an effective construction sequence of radius-$r$ width at most $w$, one can decide the sentence in time $f(w,q)\,|V(G)|^3$. Finding the sequence is not part of this bound.

## Idea

The source's idea (Dreier and Toruńczyk) (not read; unverified): Think of a partially built graph as a record of the vertex pairs whose adjacency has been decided. A path through these pairs can use a known non-edge just as it can use a known edge. The width bound limits how many parts a vertex sees along short paths of this kind. Keep the vertex’s logical type using just the names of those parts. A resolve operation may bring new names within reach; the locality theorem explains how to recover the information needed for the update without increasing the quantifier rank. The cubic bound comes from at most quadratically much work per operation and linearly many effective operations for fixed width.

## Statements

- [Cubic-time model checking from a witness](cubic-model-checking.md)
- [Construction sequences and their width](construction-sequences.md)
- [Length of an effective construction sequence](effective-length.md)
- [Distance rank and local types](distance-rank-and-types.md)
- [A finite set of local type codes](bounded-local-types.md)
- [Rank-preserving locality](rank-preserving-locality.md)
- [Recovering all vertex types in a fixed signature](recovering-global-types.md)
- [Updating types when the Gaifman graph grows](gaifman-increasing-updates.md)
- [The local-type invariant along a construction sequence](updating-local-types.md)

## Sources

- Jan Dreier and Szymon Toruńczyk, “Merge-Width and First-Order Model Checking,” STOC 2025, 1944–1955. The numbering used here is that of [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Sections 3–5.
