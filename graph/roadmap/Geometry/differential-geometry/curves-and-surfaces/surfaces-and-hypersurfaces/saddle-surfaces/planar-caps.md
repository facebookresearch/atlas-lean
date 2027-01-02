# Detecting saddle surfaces by planar caps

A smooth surface is saddle if and only if it contains no planar cap: a disc whose boundary lies in a plane and whose interior stays strictly on one side. A planar loop alone is no obstruction.

## Expansion

- Define a *cap* (or *hat*) of a surface $\Sigma \subset \mathbb{R}^3$ as an embedded closed topological disc $\Delta \subseteq \Sigma$ whose [boundary](../../../differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md) $\partial \Delta$ lies in an affine plane $\Pi$ while $\Delta \setminus \partial \Delta$ lies strictly in one open half-space bounded by $\Pi$ (Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 13B, p. 112).
- Prove that a [compact](../../../../../Topology/compactness/compact-subsets/compact-subset.md) saddle surface $\Sigma$ with boundary $\partial \Sigma$ contained in an affine plane $\Pi$ lies entirely in $\Pi$ (Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 13B, Lemma 13.6 and Proposition 13.10, pp. 111–112).
- Prove that at a point $p$ of a smooth surface $\Sigma$ where both principal curvatures are positive, the tangent-normal graph representation $z = f(x, y)$ is [strictly convex](../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md) in a neighborhood of $(0, 0)$ and has a local minimum there (Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 12C, Lemma 12.9, pp. 106–107).
- Prove that if the tangent-normal graph $z = f(x, y)$ at $p$ is [strictly convex](../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md) on a closed disc $U$ about $(0, 0)$ with $f(0, 0) = 0$ and $df(0, 0) = 0$, then $\Delta_\varepsilon = \{(x, y, f(x, y)) : (x, y) \in U,\ f(x, y) \le \varepsilon\}$ is a cap of $\Sigma$ for every sufficiently small $\varepsilon > 0$ (stated without proof in Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 13B, proof of Proposition 13.10, p. 112).
- Prove that the waist circle $z = 0$ of the one-sheeted hyperboloid $x^2 + y^2 - z^2 = 1$ is a planar closed curve on a saddle surface that bounds no cap in the hyperboloid (Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 13B, remark after Proposition 13.10, p. 112).

- A cap (also called a hat) is an embedded closed topological disc in the surface with boundary in an affine plane and interior in one of the two **open** half-spaces. The waist circle of the one-sheeted hyperboloid $x^2+y^2-z^2=1$ is planar but is not the boundary of such a disc.
- For a smooth strictly convex function $f$ on the whole plane attaining its minimum $m$, the graph above $\{f\le m+\varepsilon\}$ is diffeomorphic to a closed disc for every $\varepsilon>0$. The level lies above the minimum, which need not have positive-definite Hessian.
- A smooth surface is saddle exactly when it contains no cap. On the saddle side the boundary hull traps a disc with planar boundary in that plane. In the other direction a point with $K>0$ has a locally strictly convex height graph after choosing the normal; cutting at a nearby regular height produces a smooth cap. Thus testing smooth discs already suffices for smooth surfaces.
- Invertible affine maps of three-space preserve the saddle property: they carry cap discs, planes and their two sides to objects of the same kind. This conclusion concerns the sign condition, not preservation of the numerical Gaussian curvature.
- For an embedded topological surface one can take absence of caps as the definition of being saddle. It requires neither a tangent plane nor a curvature tensor on the surface.

## Depends on

- [Convex hull containment for a compact saddle](boundary-bounds.md)
- [First-order condition for convexity](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)

## Proof depends on

- [Boundary of a manifold](../../../differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Convex and strictly convex functions](../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §13B, proposition 13.10 and exercises 13.11–13.12, pp. 112–113; §13D, p. 116; hints p. 199.
