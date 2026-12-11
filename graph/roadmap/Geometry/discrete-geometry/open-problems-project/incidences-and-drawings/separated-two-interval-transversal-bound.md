# Tardos’s transversal bound for separated 2-intervals

Let $\mathcal H$ be a finite family of separated 2-intervals on two fixed disjoint copies of the real line. If the largest pairwise disjoint subfamily has size $\nu(\mathcal H)$, there is a set of at most $2\nu(\mathcal H)$ points on the two lines together that meets every member. In other words,

$$
\tau(\mathcal H)\le 2\nu(\mathcal H).
$$

The two components have prescribed lines; this is not the theorem for unions of two intervals on a single line.

## Depends on

- [Separated 2-intervals and their transversals](separated-two-intervals.md).

## Proof depends on

- In Kaiser's proof, Lemma 3.1 bounds the matching number of the auxiliary bipartite graph by $\nu(\mathcal H)$. Lemma 3.3, using Ramos's product-of-spheres theorem (Theorem 3.2), supplies the weight-regular graph and a lower bound on its fractional matching number if it has an edge.
- [Kőnig’s theorem for a finite bipartite graph](../../../../GraphTheory/matchings-and-flows/k-nig-s-theorem/konig-matching-cover-general.md) equates its maximum matching and minimum vertex cover sizes, so the fractional matching number cannot exceed the matching number.

## Sources

- T. Kaiser, [*Transversals of d-Intervals*](https://doi.org/10.1007/PL00009315), *Discrete & Computational Geometry* **18** (1997), 195–203, Theorem 1.1 (Tardos), p. 196. Theorem 1.4, p. 197, also gives this bound with $d=2$; its bipartite case is proved in §3, pp. 201–203.
