# What a universal bound for shortest arcs controls

On a smooth surface the ambient turn of a unit-speed arc is the length of its **unit tangent** path on the sphere. For a nonsmooth arc use polygonal turn: sample the arc in order, sum the changes of forward direction between nonzero successive edges, and take the supremum over samples. The surface **normal** traces a different path. On a convex polyhedron one can see the distinction at an edge: the angle through which the traveller turns need not be the angle between the two face normals. Both measurements count the traversal, not just its image as a set.

## Expansion

- Lebedeva–Petrunin's Theorem 1.1 gives $\Phi(c)\le 1000^{1000}$ for a geodesic $c$ that realises the intrinsic boundary distance between its two endpoints on a convex surface in $\mathbb R^3$. Here a convex surface is the boundary of a closed convex set with nonempty interior. The boundary need not be smooth, bounded or strictly convex; $\Phi$ is measured in ambient three-space by the inscribed polygons above. The numerical bound is universal, not claimed optimal, and does not come from taking a limit of a concentric-ball estimate.
- The universal constant cannot be $2\pi$: Bárány, Kuperberg and Zamfirescu construct a convex polyhedron and two boundary points whose **unique** shortest boundary path has turn strictly greater than $2\pi$. The turn here sums angles at interior joints; no closing chord or angle at an endpoint is included.
- A uniform bound on tangent turn does not bound the travel of the normal. In the polyhedral formulation, join the successive outward normals of the faces visited across edges by shorter great-circle arcs. For each $M>0$ there is a convex polytope in three-space and a shortest boundary path for which the sum of these normal angles exceeds $M$. This is a family of finite examples, not a claim that a smooth compact geodesic arc on one smooth surface has a nonrectifiable normal trace.
- Even an upper bound on length by the intrinsic diameter does not let one replace a minimiser by an arbitrary geodesic. On the ellipsoid $x^2+y^2+z^2/A^2=1$ with $A>1$, the unit equator is a geodesic: its unit-speed acceleration is inward normal. Follow it for $2\pi n+1$ units to a point also reachable by an arc of length $1$. Its turn is $2\pi n+1$, yet the distance between the poles is at least their chord $2A$. Taking $2A>2\pi n+1$ gives arbitrarily large turn with length below the diameter and with distinct endpoints.

## Depends on

For nonsmooth arcs the statement uses polygonal-supremum turn (Lebedeva–Petrunin, §2), rather than an integral of classical pointwise curvature.

For the general theorem the solid is closed, convex, and has nonempty interior, as in §2 of Lebedeva–Petrunin. Compactness is an extra hypothesis for the polyhedral examples below the theorem, not a prerequisite for its bound.

- [The compact case: a convex body in Euclidean space](../convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md)
- [Length of the unit tangent from its speed](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [A distance-realising segment in a metric space](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md) (use boundary distance, not chord distance)

## Sources

- N. Lebedeva and A. Petrunin, [*On the total curvature of minimizing geodesics on convex surfaces*, arXiv:1511.07911v3](https://arxiv.org/pdf/1511.07911v3), Theorem 1.1 and §§1–2, pp. 1–3 (universal estimate, curve turn and meaning of convex surface); §12, p. 17 (why even a diameter restriction cannot replace minimality). The equator calculation illustrates the latter distinction.
- I. Bárány, K. Kuperberg and T. Zamfirescu, [*Total curvature and spiralling shortest paths*, arXiv:math/0301338](https://arxiv.org/pdf/math/0301338), §3, Theorem 2, p. 6 (unique shortest path exceeding a full turn), and §4, Remark 3, p. 8 (unbounded sum of face-normal angles, including the example credited to J. Pach). That sum is not the spiralling number about the chord studied in their Theorem 3.
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), Exercise 15.23, p. 131 and remark following Exercise 15.28, p. 133 (the one-sided comparison with the normal path and the stronger assertion it does not give).
