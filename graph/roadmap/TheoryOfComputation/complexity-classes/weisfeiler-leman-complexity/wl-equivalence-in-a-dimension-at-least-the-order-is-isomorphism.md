# Weisfeiler–Leman equivalence in a dimension at least the order is isomorphism

Let $G$ and $H$ be [finite simple graphs](graph.md) with the same number $n\ge1$ of vertices, and let $k$ be a natural number with $k\ge2$ and $k\ge n$. Then $G$ and $H$ are [Weisfeiler–Leman equivalent](equivalent.md) in dimension $k$ if and only if they are isomorphic. Equality of the [tuple histograms](tuple-histogram.md) at round $0$ already implies that they are isomorphic.

Consequently, if $n\ge2$, then for every $k\ge2$ the graphs $G$ and $H$ are equivalent in dimension $k$ if and only if they are equivalent in dimension $\min\{k,n\}$.

## Depends on

- [Finite simple graphs on `Fin n`](graph.md)
- [Weisfeiler–Leman equivalence](equivalent.md)
- [Tuple histogram](tuple-histogram.md)
- [`k`-dimensional Weisfeiler–Leman tuple coloring](tuple-color-2.md)

## Proof depends on

- Composing a tuple with a map commutes with replacing an entry, $f\circ v[i\mapsto z]=(f\circ v)[i\mapsto f(z)]$ (plain text; Mathlib, `Function.comp_update`); and reindexing the full finite universe by a bijection preserves the multiset of values: for a bijection $e$ and any $c$, the multiset of $c(e(z))$ over all $z$ equals the multiset of $c(z')$ over all $z'$ (plain text; Mathlib, `Multiset.map_univ_val_equiv`, `Multiset.map_map`), applied to the vertices and to the induced bijection $v\mapsto f\circ v$ of $k$-tuples.
- A value occurs in the image multiset of a function exactly when it is the value at some point (plain text; Mathlib, `Multiset.mem_map`), for a tuple of $H$ with a given round-0 color.
- An injective map between finite sets of the same size is a bijection (plain text; Mathlib, `Finite.injective_iff_surjective`), and for $k\ge n\ge1$ there is a surjective map from $\{0,\dots,k-1\}$ onto the $n$ vertices (plain text).
- Induction on the round $s$ (plain text).

## Expansion

- Formalize the statement.

## Sources

- The statement is Lemma 2.2 of the manuscript cited on the page on [the connected subcubic language in exponential time](connected-subcubic-wl-equivalence-in-exptime.md) (not read; unverified); the proof given with this page is derived here.
