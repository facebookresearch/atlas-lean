# Hausdorff limits of convex fair partitions

Fix a convex polygon $P\subset\mathbb R^2$ and an integer $n\ge 1$. For each integer
$m\ge 1$, let $(Q_{m,1},\ldots,Q_{m,n})$ be a convex fair partition of $P$. Its pieces
are closed and convex, have nonempty pairwise disjoint interiors and have union $P$.
They have equal Lebesgue areas and equal perimeters, where
$\operatorname{per}(A)=\mathcal H^1(\partial A)$.

There are a strictly increasing sequence of indices $m_k$ and a convex fair partition
$(Q_1,\ldots,Q_n)$ of $P$ such that, for each $1\le i\le n$,

$$
d_H(Q_{m_k,i},Q_i)\longrightarrow 0,\qquad
\operatorname{per}(Q_{m_k,i})\longrightarrow\operatorname{per}(Q_i).
$$

Here $d_H$ denotes the Hausdorff distance. Each limit piece has area $\lambda(P)/n>0$,
where $\lambda$ is planar Lebesgue measure.

## Depends on

- [Convex polygons](is-convex-polygon.md)
- [Convex fair partitions](is-convex-fair-partition.md)
- [The Hausdorff metric on nonempty compact sets](../../../../Topology/metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)

## Proof depends on

- [Compactness of a finite convex hull](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md), for the containing polygon.
- [Blaschke selection theorem](../../convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/mixed-volumes-and-aleksandrov-fenchel/blaschke-selection-theorem.md), for each of the finitely many labels.
- [A convex frontier is Haar-null](../../../../MeasureTheory/lebesgue-measure/null-sets/null-boundaries-of-convex-sets/a-convex-frontier-is-haar-null.md), for the area of the pieces.
- [Area and perimeter in the Hausdorff metric](area-and-perimeter-in-the-hausdorff-metric.md), first for area and then for perimeter at limits with interior.

## Sources

The compactness assertion for fair partitions is derived here from selection and continuity.
