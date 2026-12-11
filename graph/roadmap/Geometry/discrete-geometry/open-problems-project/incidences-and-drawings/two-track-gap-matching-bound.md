# Matchings in the two-track gap graph give disjoint 2-intervals

Let $\mathcal H$ be a finite family of separated 2-intervals with a nonempty closed segment strictly inside the unit interval on each track. Fix $n\ge 1$ and any pair of cut parameters $z=(z^1,z^2)\in S^n\times S^n$. The associated weighted gap graph $M(z)$ has the following properties:

1. Its matching number is at most $\nu(\mathcal H)$, the largest size of a pairwise disjoint subfamily. The matching number of a graph is the largest number of edges with no shared vertex.
2. Replacing either sphere vector $z^r$ by its antipode $-z^r$ leaves the graph and every edge weight unchanged.
3. If coordinate $z_j^r=0$, then gap vertex $(r,j)$ is isolated. Here $r\in\{1,2\}$ and $0\le j\le n$.

## Depends on

- [Kaiser's weighted gap graph for two interval tracks](two-track-weighted-gap-graph.md).
- [Separated 2-intervals and their packing number](separated-two-intervals.md).

## Proof depends on

Choose one escaping member per edge of a matching. Distinct matching edges use different gaps on both tracks, so the chosen members are pairwise disjoint. The cuts use squared coordinates, hence a sign reversal does not change them. A zero coordinate makes its gap empty, so no edge uses that gap.

## Sources

- T. Kaiser, [*Transversals of d-Intervals*](https://doi.org/10.1007/PL00009315), *Discrete & Computational Geometry* **18** (1997), §3, p. 201, Lemma 3.1(i)–(iii), specialized to two tracks; see the matching argument for Lemma 2.2(i), pp. 198–199.
