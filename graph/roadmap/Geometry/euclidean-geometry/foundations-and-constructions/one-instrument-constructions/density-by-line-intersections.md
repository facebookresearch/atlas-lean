# Four points generate a dense set by joins and line intersections

Start with four distinct marked points in $\mathbb R^2$ and no lines. Suppose no three of the points are collinear and no two of their six joining segments are parallel. At each step keep all previous points and lines and perform one of the following operations:

- Draw the complete line through two distinct marked points.
- Mark the intersection of two distinct nonparallel lines already drawn.

For every open disk of positive radius in the plane, some finite sequence of these operations leaves at least one marked point in the disk. The sequence may depend on the disk. No other points or curves are supplied.

## Depends on

- [The line through a point in a given direction](../../../polygon-geometry/polygons/illumination-of-mirrored-rooms/line-through.md)
- [Open balls](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Homogeneous coordinates for the completed affine plane](../../../affine-and-projective-geometry/projective-spaces-and-incidence/incidence-theorems-and-coordinates/homogeneous-coordinates-for-the-completion.md), over $\mathbb R$.
- [A projectivity matching two frames](../../../affine-and-projective-geometry/projective-transformations-and-cross-ratio/fundamental-theorem-of-projective-frames.md), for the vertices of a square and the four marks.
- [Powers tending to zero](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-pow-at-top-nhds-zero-iff.md), for the mesh of successive bisections.

## Sources

- Arseniy Akopyan and Roman Fedorov, [*Two circles and only a straightedge*](https://arxiv.org/abs/1709.02562v2), *Proceedings of the American Mathematical Society* 147 (2019), 91–102, arXiv v2 of December 25, 2017, §2, Remark 5(iv), p. 3, and §5, proof of Proposition 15, pp. 9–10 (not read; unverified).
