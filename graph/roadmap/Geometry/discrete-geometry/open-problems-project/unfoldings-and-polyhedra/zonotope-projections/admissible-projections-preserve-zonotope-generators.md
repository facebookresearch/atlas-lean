# Admissible projections keep zonotope generator directions distinct

Let $Z\subset\mathbb R^3$ be a full-dimensional zonotope given by a translation of the Minkowski sum of the segments $[0,g_i]$, where $g_1,\ldots,g_r$ are nonzero and pairwise noncollinear. Let $u$ be a unit direction not parallel to the plane of any facet of $Z$, and let $\pi_u$ be orthogonal projection onto $u^\perp$. Then $\pi_u(Z)$ is, up to a translation in this plane, the Minkowski sum of the segments $[0,\pi_u(g_i)]$. The vectors $\pi_u(g_i)$ are all nonzero and pairwise noncollinear. Thus the projected zonogon has the same number of generator directions as $Z$.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](../k-equiprojective-convex-polyhedra.md), for admissible directions and orthogonal projection.
- [Minkowski sum of two convex polygons](../../../../../ComputerScience/computational-geometry/minkowski-sums/minkowski-sum-of-two-convex-polygons.md), for the definition of the sum of sets.

## Proof depends on

- [Face of a convex polytope](../../../part-01/platonic-solids-and-regular-polytopes/is-face.md), for a facet as a supporting face of codimension one.
- [Maximizers of a continuous linear functional on a Minkowski sum](../../../../convex-geometry/exposed-and-extreme-faces/to-exposed-add.md), for the face parallel to the span of two generator directions.

## Sources

- T. Buffière and L. Pournin, [*Many Equiprojective Polytopes*](https://doi.org/10.1007/s00454-024-00681-7), Discrete & Computational Geometry 74, 337–357; [authors' version of 4 July 2024](https://arxiv.org/abs/2307.11366v2), §2, the projection formula and noncollinearity statement in the proof of Proposition 2.1; §4, the paragraph preceding Theorem 4.3 on exposed faces of Minkowski sums.
