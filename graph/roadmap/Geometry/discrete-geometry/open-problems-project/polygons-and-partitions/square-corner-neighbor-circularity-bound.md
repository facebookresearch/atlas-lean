# Square corner-neighbor lower bound for partition circularity

For every finite convex polygonal partition $\mathcal P$ of the unit square, allowing vertices on its sides or in its interior, its circularity satisfies

$$
\Gamma(\mathcal P)\geq 1.2886.
$$

This is a lower bound on the maximum of the pieces' circularities: at least one piece has a ratio this large. It does not bound the circularity of every piece or give a partition attaining the bound. The decimal in the statement is a conservative weakening of the bound reported in the source.

## Depends on

- [Circularity of a convex partition](circularity-of-a-convex-partition.md)

## Proof depends on

- [Interior-angle lower bound for a piece's circularity](corner-angle-lower-bound-for-partition-circularity.md)

## Expansion

Isolate the geometry of a corner piece and the pieces meeting the neighboring junctions along the square sides. Split off the estimates relating the adjacent angles to the inscribed disk of the corner piece and to distances between boundary vertices. State and check the quantitative angle comparison after accounting for the possible boundary cases. The proof must produce a lower bound for the worst piece, not for the minimum of the corner and neighbor ratios.

## Sources

- Mirela Damian and Joseph O’Rourke, *Partitioning Regular Polygons into Circular Pieces I: Convex Partitions*, Proceedings of the 15th Canadian Conference on Computational Geometry (2003), §4.3, Theorem 4 (lower bound); [full version, arXiv:cs/0304023v1](https://arxiv.org/abs/cs/0304023v1), §5.3 (corner and side junction estimates).
