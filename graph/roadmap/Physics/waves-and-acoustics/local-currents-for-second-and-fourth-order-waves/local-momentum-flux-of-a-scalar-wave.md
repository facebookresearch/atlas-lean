# Local momentum flux of a scalar wave

Let $u(x,t)$ be a real $C^2$ solution of $u_{tt}=c^2\Delta_xu$ on an open space-time region in $\mathbb R^3\times\mathbb R$, with constant $c>0$. Write $u_i=\partial_{x_i}u$ and let $\delta_{ij}$ be one for $i=j$ and zero otherwise. For each spatial component $i$, define the momentum density and its flux by

$$p_i=u_tu_i,\qquad F_{ij}=\tfrac12(c^2|\nabla_xu|^2-u_t^2)\delta_{ij}-c^2u_i u_j.$$

They satisfy the local conservation law $\partial_t p_i+\sum_{j=1}^3\partial_{x_j}F_{ij}=0$. The sign of the flux here goes with the choice $p_i=+u_tu_i$.

## Depends on

- [Partial derivative on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Gradient of a function on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Divergence of a vector field](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md): take the divergence of row $i$ of the spatial flux, not of its diagonal alone.

## Proof depends on

- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): expand each differentiated product. The time derivative contributes $u_{tt}u_i+u_t\partial_tu_i$, and differentiating the diagonal flux contributes $c^2\sum_j u_j\partial_i u_j-u_t\partial_i u_t$.
- [Symmetry of the Hessian](../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-symmetric.md): commute the spatial and time derivatives, and then the two spatial derivatives. After cancellation the residual is $(u_{tt}-c^2\Delta_xu)u_i$. This is local: at each interior point one may apply mixed-partial symmetry in a neighborhood, in space and time together. Multiply by a smooth cutoff supported in the region and equal to one near the point, then extend by zero to apply the global Hessian theorem.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=405), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §14.1.1, Remark 14.1.2, (14.1.8), and §14.1.2, Example 14.1.1, (14.1.11) and (14.1.13), p. 395. The example states the local law; the product-rule calculation indicated above verifies it independently.
