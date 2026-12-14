# Generalized Wang tiles

Fix a finite set $C$ of colors. A *generalized Wang tile* over $C$ is a nonempty finite set $T\subseteq\mathbb Z^2$ of cells whose union of closed unit grid squares is simply connected, together with a label in $C$ on every boundary unit edge. A boundary unit edge is an edge incident to exactly one square of $T$. Removing the colors leaves a *tile* in Yang's terminology. If the cells are connected through shared edges, $T$ is a [polyomino](polyomino-shape.md). In general they need not be: distinct edge-components may meet at grid vertices.

A tiling of a region by a finite set of generalized Wang tiles is a partition of the region into translated copies of the tiles such that, whenever two different copies share a whole unit edge, the two colors on that edge agree. Contacts at a vertex impose no condition, and neither does an edge on the boundary of the region. Rotations and reflections are not allowed.

An ordinary [Wang tile](../wang-tiles-and-valid-tilings.md) is the special case in which $T$ is one unit square, and [Wang bars](../wang-bars-and-the-tiling-problem-for-k-wang-bars.md) are the case in which $T$ is a horizontal strip of $\ell$ unit squares.

A tiling of a rectangle $[n\times m]$, where $n,m\ge1$, by generalized Wang tiles is *white-bordered* when every unit edge on the rectangle's exterior boundary carries one distinguished white color.

## Depends on

- [Polyomino Shape](polyomino-shape.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

None.

## Sources

- J. Yang, “Rectangular tileability and complementary tileability are undecidable”, European Journal of Combinatorics 41 (2014), pp. 20–34, doi:10.1016/j.ejc.2014.03.008. Author manuscript arXiv:1212.3380v1, §2, pp. 2–3, and Appendix A.
