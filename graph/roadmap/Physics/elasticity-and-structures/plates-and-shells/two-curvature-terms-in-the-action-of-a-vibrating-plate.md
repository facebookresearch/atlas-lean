# Two curvature terms in the action of a vibrating plate

Let $u(x,t)$ be a smooth real transverse displacement on a bounded planar region $\Omega$ over a finite time interval $I$. For constant bending coefficients $\alpha,\beta$ and a smooth load $f$, consider the unit-mass action

$$S[u]=\frac12\int_I\!\int_\Omega\left(u_t^2-\alpha\sum_{i,j=1}^2 u_{x_i x_j}^2-\beta(\Delta u)^2+2fu\right)dx\,dt.$$

Stationarity under smooth variations compactly supported in the space-time interior implies

$$u_{tt}+(\alpha+\beta)\Delta^2 u=f,$$

where $\Delta^2 u=\Delta(\Delta u)$. The action sums over ordered pairs, so the two mixed Hessian entries are both counted. The interior equation uses only the sum of the coefficients; this does not mean the boundary conditions depend only on their sum.

## Depends on

- [Hessian matrix](../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md): use both diagonal entries and both off-diagonal entries of the spatial Hessian.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): the Laplacian uses the trace of the spatial Hessian; its square as an operator is applied twice.

## Proof depends on

- [Strict derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): differentiate the squared norms of the scalar velocity, Hessian matrix and scalar Laplacian in a test direction.
- [Integration by parts on `ℝⁿ`](../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md): one integration by parts in time and two in space move the derivatives off a compactly supported smooth variation.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): commute the mixed derivatives of the smooth displacement so both fourth-order bulk terms are bi-Laplacians.
- [Extension lemma for smooth functions](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): if the continuous interior residual had strict sign at a point, the square of a smooth cutoff equal to one there and supported in a small neighborhood would detect it.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=332), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.2, Example 10.5.6, action (10.5.35), equation (10.5.36) and the boundary-condition observation after (10.5.37), p. 322; §10.4.5, (10.4.31), p. 316, for variation with second spatial derivatives.
