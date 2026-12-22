# How confinement pays for length

A long curve in a small ball cannot keep travelling nearly straight. What matters for an arc is also how its endpoint velocities point relative to the centre. For a closed polygon the same bookkeeping uses the jumps in direction at the vertices. In a general convex plane region the natural comparison is with the bend **per unit length** of the boundary, not its pointwise curvature.

## Expansion

- Let $c:[0,L]\to\mathbb R^n$ be smooth and unit speed in the closed ball of centre $o$ and radius $R>0$. With $T=c'$, differentiation gives $(\langle c-o,T\rangle)'=1+\langle c-o,T'\rangle\ge 1-R\kappa$. Thus $L-R\Phi\le\langle c(L)-o,T(L)\rangle-\langle c(0)-o,T(0)\rangle$.
- For a regular smooth closed traversal in that ball, position and forward unit tangent agree at the seam, so $\Phi\ge L/R$. This dimension-independent inequality is sharp for $n\ge2$: a circle of radius $R$ centred at $o$ in a two-plane has equality. Merely returning to the starting point on an interval does not cancel the endpoint term.
- Every nonconstant closed polygon in the ball satisfies the strict inequality $L<R\Phi$. For successive forward unit edges $u_i$ from vertices $p_i$, summing edge lengths cyclically gives $L=\sum_i\langle p_i-o,u_{i-1}-u_i\rangle$. At a turn $\theta_i$, the direction jump has norm $2\sin(\theta_i/2)\le\theta_i$, strictly less for $\theta_i>0$; a nonconstant closed chain has at least one such turn.
- Let $K$ be a compact convex plane region with nonempty interior, whose boundary $b$ is traversed once. For any continuous closed plane traversal $c$ in $K$ of finite positive length, the planar DNA comparison reads $\Phi(c)/L(c)\ge 2\pi/L(b)$. Here $\Phi$ counts the seam for polygonal or piecewise regular data and is the polygonal supremum in general. Indeed the polygon case suffices: inscribed polygons stay in $K$, their lengths approach $L(c)$ along suitable samples, and their turns are bounded by $\Phi(c)$. The numerator on the boundary side needs no smoothness: refining any cyclic boundary sample to include three noncollinear boundary points gives a convex polygon in boundary order, possibly with straight angles, of turn $2\pi$. Refinement bounds the original sample by $2\pi$, and the triangle alone attains it. The inner curve need not be convex or disjoint from the boundary.

## Depends on

- [A convex body in the plane](../../../../convex-geometry/convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md)
- [Ordered samples and their supremum](polygonal-samples.md)
- [Smooth pieces, cyclic turns and polygonal angles](joints.md)
- [Length of a differentiable traversal](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7](https://arxiv.org/pdf/2012.11814v7), §3E, Theorem 3.14 and Exercise 3.15, pp. 32–33, 188–189 (the integral estimate in space and its higher-dimensional setting); §4E, pp. 45–46 (Theorems 4.9–4.10). Theorem 4.9 prints a strict inequality for a polygon in the unit ball. The identity above gives an independent proof for a nonconstant cyclic polygon in $\mathbb R^n$ and any $R>0$: strictness is needed at one positive turn, not at every vertex. They **state** the comparison for a general convex plane region and refer to proofs by Lagarias–Richardson and Nazarov–Petrov; it is not deduced there from the ball estimate.
