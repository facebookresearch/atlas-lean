# The area centroid of a simple polygon

Let $n\ge 3$ and let $P=(p_1,\ldots,p_n)$ be a [simple polygon](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md) in the plane, with indices read cyclically. The complement of its boundary has exactly one bounded component, by the [Jordan curve theorem for polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md), and the polygon encloses the [region](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/is-polygon-region.md) $K(P)$, that bounded component together with the boundary: the compact set with nonempty interior whose frontier is the union of the polygon's edges.

The **area centroid** $g(P)$ of $P$ is the [center of mass](../../../../convex-geometry/convex-bodies/ulam-s-floating-body-problem/center-of-mass.md) of that region,

$$
g(P)=\frac{1}{\operatorname{area}(K(P))}\int_{K(P)}x\,dx,
$$

the integral taken against Lebesgue measure on $\mathbb R^2$ and the area being that measure of $K(P)$, which is positive because $K(P)$ has nonempty interior and finite because $K(P)$ is bounded. This center is computed from the region the polygon encloses, not from its list of vertices: it is not by definition the [arithmetic mean](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md) $n^{-1}\sum_i p_i$ of the vertices, which is the center the [vertex-centroid question](vertex-centroid-polygon-regularization.md) uses.

## Depends on

- [Simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)
- [Jordan curve theorem for polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md)
- [Polygon region](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/is-polygon-region.md)
- [Center of mass](../../../../convex-geometry/convex-bodies/ulam-s-floating-body-problem/center-of-mass.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Guan, arXiv:2607.22981v3 (October 23, 2026), Section 1, Model, writes the area centroid of a simple polygon by a closed formula in its vertices: "Its orientation is the sign of its signed area $\mathcal{A}(P)$, and its area centroid is $g(P)$", namely

$$
\mathcal{A}(P)=\frac{1}{2}\sum_{i}\det(p_{i},p_{i+1}),\qquad g(P)=\frac{1}{6\mathcal{A}(P)}\sum_{i}(p_{i}+p_{i+1})\det(p_{i},p_{i+1}).
$$

Section 3, "Covariance identities", in its paragraph "Area and volume centroids", defines the same point in any dimension, for an oriented simplicial complex on $n$ vertices: "Let $\mathcal{U}$ be an open set of configurations, invariant under orientation-preserving affine maps, on which the complex is realized by nondegenerate simplices as the embedded, outward-oriented boundary of a bounded Lipschitz polyhedral domain $K(P)$. Simple polygons are the planar case, with the cycle reversed on the negatively oriented component. Let $g(P)=\frac{1}{|K(P)|}\int_{K(P)}x\,dx$ […] Signed-simplex formulas for volume and first moment make $g$ smooth on $\mathcal{U}$, and a change of variables makes it affine equivariant." The source is an unrefereed preprint.

## Sources

- E. "Jed" Herman and G. Strang (senior contributing authors), *Calculus Volume 3*, OpenStax, Rice University, 2016 (revision C3-2016-003(03/18)-MJ; print ISBN 978-1-938168-07-9), Section 5.6, "Calculating Centers of Mass and Moments of Inertia", page 596, for the centroid of a plane region: "we have expressions for the centroid of a region on the plane: $x_c=M_y/m=\iint_R x\,dA\big/\iint_R dA$ and $y_c=M_x/m=\iint_R y\,dA\big/\iint_R dA$", the constant-density case of the center of mass of a lamina, where "the center of mass is the geometric center of the object, which is called the centroid" (page 592).
- E. D. Demaine, J. S. B. Mitchell and J. O'Rourke (eds.), [*The Open Problems Project*, Problem 60: Transforming Polygons via Vertex-Centroid Moves](https://topp.openproblem.net/p60) (entry revised 15 August 2005; read 14 December 2026), which proposes the variant that uses "the area centroid rather than the vertex centroid".
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, Model, and Section 3, "Covariance identities", in its paragraph "Area and volume centroids", where the area centroid of a simple polygon is the center of mass of the enclosed region.
