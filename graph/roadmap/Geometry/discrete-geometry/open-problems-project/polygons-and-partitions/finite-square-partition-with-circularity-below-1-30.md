# A 92-piece square partition with circularity below 1.30

There is a partition $\mathcal P$ of the unit square into 92 convex polygons of positive area, allowing vertices on its sides or in its interior, with

$$
\Gamma(\mathcal P)<1.30.
$$

The construction has a pentagon at each corner and four hexagons along each side between the corner pieces. The source reports a partition circularity of about $1.29950$; the stated threshold does not use that displayed value as an exact radius ratio.

## Depends on

- [Circularity of a convex partition](circularity-of-a-convex-partition.md)

## Proof depends on

- [A closed ball in supporting halfspaces](square-partition-certificates/closed-ball-in-supporting-halfspaces.md)
- [Enclosing a finite convex hull by a disk](square-partition-certificates/enclosing-disk-of-a-finite-convex-hull.md)

## Expansion

An exact certificate for this threshold needs a subdivision with an inscribed disk and an enclosing disk for every piece, with a strict ratio below $13/10$. The drawing provides a layout, not the original analytic coordinates. The separate [rational subdivision extracted from Figure 16](square-partition-certificates/rational-square-subdivision-from-figure-16.md) has a [certificate below 1.304](square-partition-certificates/circularity-certificate-for-normalized-figure-16.md), not below $13/10$. That realization is not a proof prerequisite for this threshold. A checked realization below $13/10$, or the original construction with rigorous coordinate and disk bounds, is still needed. Verify convexity, coverage, and the two disk inequalities for each piece, without assuming exact symmetries of the drawing.

## Sources

- Mirela Damian and Joseph O’Rourke, *Partitioning Regular Polygons into Circular Pieces I: Convex Partitions*, Proceedings of the 15th Canadian Conference on Computational Geometry (2003), §4.2, Figure 5 (92 pieces and reported ratio); [full version, arXiv:cs/0304023v1](https://arxiv.org/abs/cs/0304023v1), §5.2 (construction details).
