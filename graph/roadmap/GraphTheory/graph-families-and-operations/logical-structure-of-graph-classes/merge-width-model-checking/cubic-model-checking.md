# Cubic-time model checking from a witness

Fix $q,w\in\mathbb N$. For every first-order graph sentence $\varphi$ of quantifier rank $q$, there is an algorithm that takes a finite graph $G$ and an effective construction sequence for $G$ of radius-$r$ width at most $w$, and decides whether $G\models\varphi$ in time $f(w,q)\,|V(G)|^3$ for a fixed function $f$. One can take $r=2\rho(1,q)$, where $\rho$ is the radius function of [Distance rank and local types](distance-rank-and-types.md). The sentence is fixed before the input graph is given; the algorithm is nonuniform in $q$ and $w$.

## Comparison

For a fixed bounded-expansion class and fixed radius, a witness can be constructed in linear time. For bounded twin-width, the input must include a contraction sequence witnessing the width bound; that sequence can be converted into a suitable witness in linear time for fixed twin-width. These [two special cases](../bounded-merge-width-contains-bounded-expansion-and-twin-width.md) explain the scope of the theorem, not the exponent: the earlier algorithms of Dvořák, Král’ and Thomas and of Bonnet, Kim, Thomassé and Watrigant are linear in $|V(G)|$ for fixed parameters. The cubic algorithm does not recover their linear bounds.

## Depends on

- [Construction sequences and their width](construction-sequences.md)
- [Distance rank and local types](distance-rank-and-types.md)

## Proof depends on

- [Length of an effective construction sequence](effective-length.md)
- [The local-type invariant along a construction sequence](updating-local-types.md)

## Sources

- J. Dreier and S. Toruńczyk, “Merge-Width and First-Order Model Checking,” [STOC 2025](https://doi.org/10.1145/3717823.3718259); [full version, arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Theorem 1.11 and the comparison immediately following it; Sections 4.2 and 5.2, proof of Theorem 1.11.
