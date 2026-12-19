# Tardos’s transversal bound for separated 2-intervals

Let $\mathcal H$ be a finite family of separated 2-intervals on two fixed disjoint copies of the real line. If the largest pairwise disjoint subfamily has size $\nu(\mathcal H)$, there is a set of at most $2\nu(\mathcal H)$ points on the two lines together that meets every member. In other words,

$$
\tau(\mathcal H)\le 2\nu(\mathcal H).
$$

The two components have prescribed lines; this is not the theorem for unions of two intervals on a single line.

## Depends on

- [Separated 2-intervals and their transversals](separated-two-intervals.md).

## Proof depends on

- [Matchings in the two-track gap graph](two-track-gap-matching-bound.md) have size at most the packing number $k=\nu(\mathcal H)$.
- [A weight-regular choice of cuts](two-track-weight-regular-cuts.md) on the two tracks has fractional matching number at least $n+1$ if its gap graph has an edge, where $n$ is the number of cuts on each track.
- [Kőnig’s theorem for a finite bipartite graph](../../../../GraphTheory/matchings-and-flows/k-nig-s-theorem/konig-matching-cover-general.md) gives a vertex cover of size equal to the matching number, so the fractional matching number cannot exceed $k$. For a nonempty family take $n=k$. The gap graph then has no edge, so the cuts meet every member. The empty family needs no cuts.

The gap lemmas use two nonempty components inside unit intervals. For a finite family, a missing component can first be filled by a private segment disjoint from all other components on that track, then all coordinates rescaled into the open unit intervals. This preserves disjointness. A piercing point on a private segment can be replaced by a point of its owner's original component, without losing a hit on any other member.

## Sources

- T. Kaiser, [*Transversals of d-Intervals*](https://doi.org/10.1007/PL00009315), *Discrete & Computational Geometry* **18** (1997), 195–203, Theorem 1.1 (Tardos), p. 196. Theorem 1.4, p. 197, also gives this bound with $d=2$. For the reduction to nonempty components see the normalization on p. 197 and at the start of §3, p. 201. The bipartite argument concludes on pp. 202–203.
