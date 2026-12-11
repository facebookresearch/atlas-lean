# Local energy flux for the biharmonic wave equation

Let $u(x,t)$ be a smooth real solution of $u_{tt}+\Delta_x^2u=0$ on an open space-time region. Here $\Delta_x^2=\Delta_x\Delta_x$. Write $u_j=\partial_{x_j}u$, $u_{jk}=\partial_{x_k}\partial_{x_j}u$, and let the indices run over the spatial coordinates. Define

$$e=\tfrac12\left(u_t^2+\sum_{i,j}u_{ij}^2\right),\qquad J_k=u_t\,\partial_{x_k}\Delta_xu-\sum_j u_{jk}\,\partial_{x_j}u_t.$$

Then $\partial_t e+\sum_k\partial_{x_k}J_k=0$. The bending term uses all ordered entries of the spatial Hessian, not the square of its trace. This is a pointwise identity, without an imposed boundary condition.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Hessian matrix](../../../Analysis/real-functions/multivariable-calculus/hessian-matrix/hessian-matrix.md)
- [Divergence of a vector field](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Gradient of a function on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)

## Proof depends on

- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): expand the time derivative of the energy and the spatial divergence. The sum $\sum_{j,k}u_{jk}\partial_tu_{jk}$ cancels the differentiated gradient of $u_t$ in the second flux term.
- [Symmetry of the Hessian](../../../Analysis/real-functions/multivariable-calculus/hessian-matrix/hessian-matrix-symmetric.md): apply symmetry also to the first derivatives of the smooth field: $\sum_k\partial_k u_{jk}=\partial_j\Delta_xu$. Thus the two gradient cross terms cancel; the residual is $u_t(u_{tt}+\Delta_x^2u)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=406), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §14.1.2, Example 14.1.3, (14.1.16)–(14.1.17), p. 396; scalar conservation law (14.1.7), p. 395.
