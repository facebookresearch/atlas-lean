# Interfaces in a convex polygon partition

Let $P\subset\mathbb R^2$ be a convex polygon and $n\ge 1$ an integer. Suppose the closed
convex sets $Q_1,\ldots,Q_n$ have union $P$ and have nonempty, pairwise disjoint interiors.
No equality of areas or perimeters is required.

Each $Q_i$ is a convex polygon. For $i<j$, the intersection $Q_i\cap Q_j$ lies in the
boundaries of both pieces and is empty, a point or a closed line segment. The set of
internal cut points is

$$
\operatorname{int}P\cap\bigcup_{i=1}^n\partial Q_i
=\operatorname{int}P\cap\bigcup_{i<j}(Q_i\cap Q_j).
$$

Segments of the cut are taken relative to $\operatorname{int}P$: an endpoint on
$\partial P$ is excluded. A point is allowed as a degenerate segment. For $n=1$ the
cut is empty.

Outside a finite set of points, each point of $\partial P$ belongs to exactly one piece
boundary and each internal cut point belongs to exactly two piece boundaries.

## Depends on

- [Convex polygons](is-convex-polygon.md)
- [Convex set](../../convex-set.md)

## Proof depends on

- [Compactness of a finite convex hull](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md)
- [Separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md), applied to the interiors of two pieces.

## Sources

The interface description and the boundary multiplicities are derived here.
