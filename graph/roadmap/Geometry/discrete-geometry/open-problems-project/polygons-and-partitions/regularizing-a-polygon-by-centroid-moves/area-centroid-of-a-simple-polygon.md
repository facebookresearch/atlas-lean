# The area centroid of a simple polygon

Let $n\ge 3$ and let $P=(p_1,\ldots,p_n)$ be a [simple polygon](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/is-simple-polygon.md) in the plane, with indices read cyclically. The complement of its boundary has exactly one bounded component, by the [Jordan curve theorem for polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md), and the polygon encloses the [region](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/is-polygon-region.md) $K(P)$, the compact set with nonempty interior whose frontier is the union of the polygon's edges.

The **area centroid** $g(P)$ of $P$ is the [center of mass](../../../../convex-geometry/convex-bodies/ulam-s-floating-body-problem/center-of-mass.md) of that region,

$$
g(P)=\frac{1}{\operatorname{area}(K(P))}\int_{K(P)}x\,dx,
$$

the integral taken against Lebesgue measure on $\mathbb R^2$ and the area being that measure of $K(P)$, which is positive because $K(P)$ has nonempty interior and finite because $K(P)$ is bounded. The area centroid of the region is not the [arithmetic mean](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md) $n^{-1}\sum_i p_i$ of the vertices, which is the center used in the [vertex-centroid question](vertex-centroid-polygon-regularization.md).

## Depends on

- [Simple polygon boundary](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/is-simple-polygon.md)
- [Jordan curve theorem for polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md)
- [Polygon region](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/is-polygon-region.md)
- [Center of mass](../../../../convex-geometry/convex-bodies/ulam-s-floating-body-problem/center-of-mass.md)
- [Centroid](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md), for the arithmetic mean of the vertices

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Guan, arXiv:2607.22981v3 (October 23, 2026), Section 1, Model, writes the area centroid of a simple polygon by a closed formula in its vertices: "Its orientation is the sign of its signed area $\mathcal{A}(P)$, and its area centroid is $g(P)$:

$$
\mathcal{A}(P)=\frac{1}{2}\sum_{i}\det(p_{i},p_{i+1}),\qquad g(P)=\frac{1}{6\mathcal{A}(P)}\sum_{i}(p_{i}+p_{i+1})\det(p_{i},p_{i+1}).
$$

" Section 3, Area and volume centroids, defines the same point by the integral above and adds: "Signed-simplex formulas for volume and first moment make $g$ smooth on $\mathcal{U}$, and a change of variables makes it affine equivariant." The source is an unrefereed preprint.

## Sources

- [The Open Problems Project, problem 60](https://topp.openproblem.net/p60), which proposes the variant that uses "the area centroid rather than the vertex centroid".
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, Model, and Section 3, Area and volume centroids, where the area centroid of a simple polygon is the center of mass of the enclosed region.
