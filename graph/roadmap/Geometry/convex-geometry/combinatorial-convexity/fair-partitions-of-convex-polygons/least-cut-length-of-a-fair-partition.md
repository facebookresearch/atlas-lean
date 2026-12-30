# Fair partitions of a convex polygon with the least cut length

Let $P\subset\mathbb R^2$ be a [convex polygon](is-convex-polygon.md) and $n\ge1$. Let $Q_1,\dots,Q_n$ be closed convex sets with nonempty and pairwise disjoint interiors and with $Q_1\cup\dots\cup Q_n=P$. Write $\operatorname{per}(Q)=\mathcal H^1(\partial Q)$, and let the **cut length** $\ell$ of the partition be the length $\mathcal H^1$ of the set of the points in the interior of $P$ that lie on the boundary of some $Q_i$.

1. The points of the last kind form a finite union of segments, and

$$
\sum_{i=1}^n\operatorname{per}(Q_i)=\operatorname{per}(P)+2\ell .
$$

2. Among the [convex fair partitions](is-convex-fair-partition.md) of $P$ into $n$ pieces there is one with the least cut length. By assertion 1 the same partitions have the least sum of the perimeters, and the least perimeter of a single piece.
3. For every convex fair partition of $P$ into $n$ pieces, $\ell\ge\sqrt{\pi n\,\lambda(P)}-\frac12\operatorname{per}(P)$, where $\lambda(P)$ is the area.

The theorem does not give a method to find a best partition.

## Depends on

- [Convex polygons](is-convex-polygon.md)
- [Convex fair partitions](is-convex-fair-partition.md)

## Proof depends on

- [Interfaces in a convex polygon partition](interfaces-in-a-convex-polygon-partition.md), for the segments relative to the interior and the boundary multiplicities.
- [Every convex polygon has convex fair partitions](convex-fair-partition-exists-holds.md)
- [Hausdorff limits of convex fair partitions](hausdorff-limits-of-convex-fair-partitions.md), for attainment of the minimum.
- [A convex frontier is Haar-null](../../../../MeasureTheory/lebesgue-measure/null-sets/null-boundaries-of-convex-sets/a-convex-frontier-is-haar-null.md), to identify the area of a piece with that of its interior.
- [Isoperimetric inequality for piecewise $C^1$ Jordan curves](../../../differential-geometry/curves-and-surfaces/plane-and-space-curves/isoperimetric-inequality/isoperimetric-inequality-for-jordan-curves.md), for polygonal boundaries.
- [Isoperimetric inequality](../../convex-bodies/extremal-volume-and-area-bounds/isoperimetric-inequality.md), in terms of one-dimensional Hausdorff measure.

## Sources

- The statement and its proof are derived here.
