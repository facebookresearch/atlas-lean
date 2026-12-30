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

- [Every convex polygon has convex fair partitions](convex-fair-partition-exists-holds.md)
- [Blaschke selection theorem](../../convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/mixed-volumes-and-aleksandrov-fenchel/blaschke-selection-theorem.md)
- [Perimeter of a convex body inside a Jordan region](../../../differential-geometry/curves-and-surfaces/plane-and-space-curves/length-by-projection/enclosed-convex-body-perimeter.md), for the monotonicity of the perimeter
- [Isoperimetric inequality for piecewise $C^1$ Jordan curves](../../../differential-geometry/curves-and-surfaces/plane-and-space-curves/isoperimetric-inequality/isoperimetric-inequality-for-jordan-curves.md)

## Expansion

A good expansion adds a page for the continuity of area and perimeter of convex bodies in the Hausdorff metric.

## Sources

- The statement and its proof are derived here.
