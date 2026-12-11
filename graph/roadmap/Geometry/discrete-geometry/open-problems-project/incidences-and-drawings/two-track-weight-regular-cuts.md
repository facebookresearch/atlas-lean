# A weight-regular choice of cuts on two interval tracks

Let $\mathcal H$ be a finite family of separated 2-intervals with a nonempty closed segment strictly inside the unit interval on each track, and let $n\ge 1$. There exists $z\in S^n\times S^n$ such that its weighted gap graph $M(z)$ is **weight regular**: the sum of incident edge weights is the same at every vertex, including across the two sides. If this graph has an edge, its fractional matching number is at least $n+1$.

The edge condition matters: an edgeless graph is weight regular with common weight zero. If an edge exists, the common incident weight is some $K>0$. Dividing every edge weight by $K$ gives a fractional matching of value $n+1$: summing the normalized incident weights over just one side counts every edge once.

## Depends on

- [Kaiser's weighted gap graph for two interval tracks](two-track-weighted-gap-graph.md).
- [Fractional matchings and the fractional matching number](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/almost-linear-flows-cuts-and-dynamic-matching/dynamic-matching-against-adaptive-adversaries/fractional-matching-number.md).

## Proof depends on

- [Sign invariance and isolation at a zero coordinate](two-track-gap-matching-bound.md), together with continuity of the gap weights, give the required symmetries and continuity for the adjacent differences of signed vertex weights on each side.
- [Ramos's product-of-spheres zero theorem](https://link.springer.com/content/pdf/10.1007/PL00009315.pdf#page=8) (Kaiser, Theorem 3.2). For the two blocks of $n$ adjacent differences, flipping one sphere vector negates its own block and preserves the other. The generalized permanent is one, so the differences have a common zero. There the incident weights agree within each side; their sum on either side is the total edge weight, so the two common weights also agree.

## Sources

- T. Kaiser, [*Transversals of d-Intervals*](https://doi.org/10.1007/PL00009315), *Discrete & Computational Geometry* **18** (1997), §3, p. 202, Theorem 3.2 (Ramos) and Lemma 3.3 with its proof, specialized to two tracks. The edge weights are defined on p. 201.
