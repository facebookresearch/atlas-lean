# How confinement pays for length

A long curve in a small ball cannot keep travelling nearly straight. What matters for an arc is also how its endpoint velocities point relative to the centre. For a closed polygon the same bookkeeping uses the jumps in direction at the vertices. In a general convex plane region the natural comparison is with the bend **per unit length** of the boundary, not its pointwise curvature.

## Expansion

- For an interval loop with $c(0)=c(L)$, the endpoint term is $\langle c(0)-o,T(L)-T(0)\rangle$. Coincident positions alone do not force this to vanish; a smooth closed traversal also matches the forward unit tangents.
- The cyclic proof of polygonal strictness is distinct from the triangle proof of Theorem 4.9. For a nonconstant cyclic polygon, omit zero-length edges and write $u_i$ for the forward unit edge from $p_i$ and $\theta_i$ for the angle from $u_{i-1}$ to $u_i$. Reindexing the sum of the edge lengths gives $L=\sum_i\langle p_i-o,u_{i-1}-u_i\rangle$. The jump has norm $2\sin(\theta_i/2)\le\theta_i$, strictly so for $\theta_i>0$. At least one turn is positive: edges of positive length all pointing in the same direction cannot close.
- Let $K$ be a compact convex plane region with nonempty interior, and let $b$ traverse its boundary once. The planar DNA comparison is $\Phi(c)/L(c)\ge 2\pi/L(b)$ for every continuous closed traversal $c$ in $K$ of finite positive length. The polygonal comparison in a general convex region is the essential step. To pass from polygons to $c$, use ordered cyclic samples whose inscribed lengths approach $L(c)$; convexity puts their edges in $K$, and their turns are bounded by $\Phi(c)$. The turn counts the seam for polygonal and piecewise regular traversals and is the supremum over inscribed polygons in general. For the boundary numerator, refine any cyclic sample by inserting three noncollinear boundary points. The refined polygon is convex in boundary order and has total turn $2\pi$, even with straight angles. Refinement cannot decrease total turn, and the inscribed triangle alone attains $2\pi$. No convexity or simplicity of $c$, or separation from $\partial K$, is assumed.

## Depends on

- [A convex body in the plane](../../../../convex-geometry/convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md)
- [Ordered samples and their supremum](polygonal-samples.md)
- [Smooth pieces, cyclic turns and polygonal angles](joints.md)
- [Length of a differentiable traversal](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on

- [Derivative of the radial component of the tangent](radial-tangent-derivative.md)
- [Endpoint estimate for an arc in a ball](confined-arc-endpoint-bound.md)
- [Sharp total curvature bound for a smooth closed curve in a ball](smooth-closed-ball-bound.md)
- [Strict total curvature bound for a closed polygon in a ball](closed-polygon-ball-bound.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7](https://arxiv.org/pdf/2012.11814v7), §3E, Theorem 3.14 and Exercise 3.15, pp. 32–33, 188–189 (the integral estimate in space and its higher-dimensional setting); §4E, pp. 45–46 (Theorems 4.9–4.10). Theorem 4.9 prints a strict inequality for a polygon in the unit ball. The identity above gives an independent proof for a nonconstant cyclic polygon in $\mathbb R^n$ and any $R>0$: strictness is needed at one positive turn, not at every vertex. They **state** the comparison for a general convex plane region and refer to proofs by Lagarias–Richardson and Nazarov–Petrov; it is not deduced there from the ball estimate.
