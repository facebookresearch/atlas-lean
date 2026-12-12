# Bomb lemma for sandpiles on ℤ³

Let a [sandpile configuration on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md) have at least five chips on every vertex $(x, y, z)$ with at least two coordinates equal to $0$, at least four chips on every vertex with exactly one coordinate equal to $0$, and at least three chips on every vertex. If the origin topples at least once, that is, if its odometer satisfies $N(0) \ge 1$, then every vertex of $\mathbb{Z}^3$ topples at least once: $N(v) \ge 1$ for all $v \in \mathbb{Z}^3$.

## Depends on

- [Periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md)

## Proof depends on

None.

## Proof sketch

In the octant $x, y, z \ge 0$, induct on $x + y + z$. A vertex with one positive coordinate, say $x$, starts with at least five chips and receives a chip when $(x - 1, y, z)$ topples; one with two positive coordinates starts with at least four and receives chips from two toppling neighbours; one with three positive coordinates starts with at least three and receives chips from three. In each case it reaches six chips and topples by completeness. The other octants follow by symmetry.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); numbering of arXiv:1508.00161v2: Section 7, Lemma 5 and its proof.
