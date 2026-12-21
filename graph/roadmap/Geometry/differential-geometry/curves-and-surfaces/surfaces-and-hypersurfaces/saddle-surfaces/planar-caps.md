# Detecting saddle surfaces by planar caps

A smooth surface is saddle if and only if it contains no planar cap: a disc whose boundary lies in a plane and whose interior stays strictly on one side. A planar loop alone is no obstruction.

## Expansion

- A cap (also called a hat) is an embedded closed topological disc in the surface with boundary in an affine plane and interior in one of the two **open** half-spaces. The waist circle of the one-sheeted hyperboloid $x^2+y^2-z^2=1$ is planar but is not the boundary of such a disc.
- For a smooth strictly convex function $f$ on the whole plane attaining its minimum $m$, the graph above $\{f\le m+\varepsilon\}$ is diffeomorphic to a closed disc for every $\varepsilon>0$. The level lies above the minimum, which need not have positive-definite Hessian.
- A smooth surface is saddle exactly when it contains no cap. On the saddle side the boundary hull traps a disc with planar boundary in that plane. In the other direction a point with $K>0$ has a locally strictly convex height graph after choosing the normal; cutting at a nearby regular height produces a smooth cap. Thus testing smooth discs already suffices for smooth surfaces.
- Invertible affine maps of three-space preserve the saddle property: they carry cap discs, planes and their two sides to objects of the same kind. This conclusion concerns the sign condition, not preservation of the numerical Gaussian curvature.
- For an embedded topological surface one can take absence of caps as the definition of being saddle. It requires neither a tangent plane nor a curvature tensor on the surface.

## Depends on

- [Convex hull containment for a compact saddle](boundary-bounds.md)
- [First-order condition for convexity](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §13B, proposition 13.10 and exercises 13.11–13.12, pp. 112–113; §13D, p. 116; hints p. 199.
