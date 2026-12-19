# Circularity of a convex partition

Let $Q$ be a planar polygon of positive area. A finite convex partition $\mathcal P$ of $Q$ is a finite collection of closed convex polygons of positive area whose union is $Q$ and whose interiors are pairwise disjoint. Their vertices need not be vertices of $Q$.

For a piece $P\in\mathcal P$, let $R(P)$ be the radius of its smallest enclosing disk and $r(P)$ the radius of its largest inscribed disk. Its circularity is $\gamma(P)=R(P)/r(P)$. The circularity of the partition is the worst piece ratio,

$$
\Gamma(\mathcal P)=\max_{P\in\mathcal P}\gamma(P).
$$

The two disks for a piece need not have the same center. The partition score takes a maximum of the individual ratios, not a ratio of radii taken from different pieces. For comparison, the piece ratio of a disk is $1$.

## Expansion

Statement prerequisites:

- [Convex polygons](../../../convex-geometry/combinatorial-convexity/fair-partitions-of-convex-polygons/is-convex-polygon.md)
- [Circumradius of a set in $\mathbb{R}^n$](../../../convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/root-bounds-for-steiner-polynomials/circumradius.md)
- [Inradius of a set in $\mathbb{R}^n$](../../../convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/root-bounds-for-steiner-polynomials/inradius.md)

Proof prerequisites:

This is a definition.

## Sources

- Mirela Damian and Joseph O’Rourke, *Partitioning Regular Polygons into Circular Pieces I: Convex Partitions*, Proceedings of the 15th Canadian Conference on Computational Geometry (2003), §1.1 (problem and ratio); [full version, arXiv:cs/0304023v1](https://arxiv.org/abs/cs/0304023v1), §1.1.
