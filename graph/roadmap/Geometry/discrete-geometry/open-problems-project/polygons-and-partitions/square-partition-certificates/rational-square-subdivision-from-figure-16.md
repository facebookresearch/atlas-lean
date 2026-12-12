# A rational square subdivision from Figure 16

Take the vertex coordinates and face cycles of the [normalized Figure 16 data](../../../../../../sources/square-partition-figure16/README.md). For each face, let its polygon be the convex hull of the vertices in its cycle. The resulting family is a partition of the closed unit square into 92 positive-area convex polygons with pairwise disjoint interiors. Its faces consist of 56 pentagons, 28 hexagons, 4 octagons and 4 dodecagons.

This is the affine-normalized rational drawing, not the original analytic coordinates of the construction. No square symmetry of the coordinates is assumed.

## Depends on

- [Circularity of a convex partition](../circularity-of-a-convex-partition.md)

## Proof depends on

The finite rational calculation uses strict supporting halfplanes, nonoverlap of convex interiors by separating projections, and exact area additivity. Coverage also uses closedness of the finite union and positivity of the area of every nonempty relatively open subset of the square.

## Expansion

Connect the rational coordinate and face-cycle data to closed convex polygons. Separate the face convexity and pairwise interior-disjointness checks from the area-to-coverage argument. The calculation uses each face, including all four central dodecagons.

## Sources

- Mirela Damian and Joseph O’Rourke, [*Partitioning Regular Polygons into Circular Pieces I: Convex Partitions*](https://arxiv.org/pdf/cs/0304023v1), arXiv:cs/0304023v1, §5.2 and Figure 16 (vector drawing; not an exact coordinate table). Published as [CCCG 2003, §4.2, Figure 5](https://web.cs.dal.ca/~cccg/papers/27.pdf).
- Derived here from the [frozen rational data and exact replay](../../../../../../sources/square-partition-figure16/README.md), dataset SHA-256 `57235501adf1b2082886f5659a60a0c5e46693669f78b410f10a2a6174ad2183`, sections “Data and provenance” and “Why the checks imply a partition.”
