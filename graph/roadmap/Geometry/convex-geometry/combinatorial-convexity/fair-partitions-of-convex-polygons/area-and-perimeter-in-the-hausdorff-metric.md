# Area and perimeter in the Hausdorff metric

Let $K$ and $K_1,K_2,\ldots$ be nonempty compact convex subsets of the Euclidean plane.
Write $\lambda$ for planar Lebesgue measure and $\operatorname{per}(A)=\mathcal H^1(\partial A)$
for the one-dimensional Hausdorff measure of the boundary of $A$. The Hausdorff distance
$d_H(A,B)$ is the least $\delta\ge 0$ such that each set lies in the closed
$\delta$-neighborhood of the other.

If $d_H(K_m,K)\to 0$, then $\lambda(K_m)\to\lambda(K)$. If in addition $K$ has nonempty
interior, then

$$
\operatorname{per}(K_m)\longrightarrow\operatorname{per}(K).
$$

In particular, both area and perimeter are continuous on planar convex bodies, meaning
compact convex sets with nonempty interior. Only the area conclusion is asserted when
the limit has empty interior.

## Depends on

- [Convex set](../../convex-set.md)
- [Convex bodies](../../convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md), in dimension two.
- [The Hausdorff metric on nonempty compact sets](../../../../Topology/metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)
- [Hausdorff measure](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md), in dimension one.

## Proof depends on

- [Support function](../../exposed-and-extreme-faces/straszewicz-s-theorem/supp-func.md), evaluated on unit directions.
- [Strict separation of a point from a closed convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md), for containment by support inequalities.
- [Separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md), for a supporting line at a boundary point.
- [The convex projection is $1$-Lipschitz](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md)
- [Hausdorff measure bound for a Lipschitz image](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-measure-bound-for-a-lipschitz-image.md), for projection and dilation.
- [Haar measure of a dilate](../../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md), for the area scaling law.

## Sources

The Hausdorff continuity statements are derived here. The proof of
[existence of fair partitions](convex-fair-partition-exists-holds.md) also treats continuity
using interior points and containment in open sets. The comparison for a
[convex body inside a Jordan region](../../../differential-geometry/curves-and-surfaces/plane-and-space-curves/length-by-projection/enclosed-convex-body-perimeter.md)
uses traversal length rather than the boundary measure used here.
