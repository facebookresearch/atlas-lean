# A 92-piece square partition with circularity below 1.30

There is a partition $\mathcal P$ of the unit square into 92 convex polygons of positive area, allowing vertices on its sides or in its interior, with

$$
\Gamma(\mathcal P)<1.30.
$$

The construction has a pentagon at each corner and four hexagons along each side between the corner pieces. The source reports a partition circularity of about $1.29950$; the stated threshold does not use that displayed value as an exact radius ratio.

## Depends on

- [Circularity of a convex partition](circularity-of-a-convex-partition.md)

## Proof depends on

The construction gives the boundary layout and its convex subdivision of the interior. An upper bound needs an inscribed disk and an enclosing disk for every piece type, with the same ratio threshold.

## Expansion

Record the vertices of the construction and the equalities identifying copies under square symmetries. Separate the verification that the pieces are convex and tile the square from the disk-containment and radius estimates across the piece types. Verify the strict threshold without treating rounded construction parameters as exact coordinates.

## Sources

- Mirela Damian and Joseph O’Rourke, *Partitioning Regular Polygons into Circular Pieces I: Convex Partitions*, Proceedings of the 15th Canadian Conference on Computational Geometry (2003), §4.2, Figure 5 (92 pieces and reported ratio); [full version, arXiv:cs/0304023v1](https://arxiv.org/abs/cs/0304023v1), §5.2 (construction details).
