# Nerve theorem for good covers

If a paracompact space is covered by a good open cover whose nonempty finite intersections are contractible, or if a subset of $\mathbb{R}^d$ is covered by finitely many compact convex sets, then the space is homotopy equivalent to the geometric realization of the nerve of the cover.

**Open-cover nerve theorem.** Let $X$ be a paracompact topological space and let $\mathcal{U} = (U_i)_{i \in I}$ be an open cover of $X$ such that for every nonempty finite subset $\sigma \subseteq I$ the intersection $U_\sigma = \bigcap_{i \in \sigma} U_i$ is either empty or contractible. Then the geometric realization $|N(\mathcal{U})|$ of the [nerve](../simplicial-complexes-from-point-clouds/nerve.md) $N(\mathcal{U})$ is homotopy equivalent to $X$:

$$|N(\mathcal{U})| \simeq X.$$

**Convex closed-cover nerve theorem.** Independently of the open-cover hypothesis, let $\mathcal{F} = (F_i)_{i=1}^m$ be a finite family of compact convex subsets of $\mathbb{R}^d$ ($d \ge 1$, $m \ge 1$), such as closed Euclidean balls $\bar{B}_{\mathbb{R}^d}(p_i, r)$ or Voronoi-restricted closed balls, and set $X = \bigcup_{i=1}^m F_i$. Then $|N(\mathcal{F})| \simeq X$ (providing the homotopy equivalence underlying [the deformation retraction of a planar union of disks onto its alpha shape](../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/delaunay-triangulations/part-02/the-union-of-disks-deformation-retracts-to-the-alpha-shape.md)).

## Depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)

## Proof depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)

## Sources

- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html), Cambridge University Press, 2002, §4G, Corollary 4G.3 (pp. 459–460).
- H. Edelsbrunner and J. L. Harer, [*Computational Topology: An Introduction*](https://doi.org/10.1090/mbk/069), American Mathematical Society, 2010, Chapter III, §III.2 (Nerve Theorem for finite collections of closed convex sets, p. 59).
- G. Carlsson, [Topology and data](https://doi.org/10.1090/S0273-0979-09-01249-X), *Bulletin of the American Mathematical Society* 46 (2009), 255–308, Theorem 2.3.
