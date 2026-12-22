# Variational modes of a free Chladni plate

Let $\Omega$ be a bounded smooth planar domain. In the free plate model with bending density $u_{xx}^2+2u_{xy}^2+u_{yy}^2$, a smooth real nonzero displacement profile $u$ on $\overline\Omega$ is a mode with parameter $\lambda\in\mathbb R$ when it is stationary for the bending integral minus $\lambda\int_\Omega u^2$. Neither the value nor the normal derivative of $u$ is prescribed on the boundary.

Equivalently, for **every** smooth real variation $v$ on $\overline\Omega$, including variations that do not vanish at the edge,

$$\int_\Omega (u_{xx}v_{xx}+2u_{xy}v_{xy}+u_{yy}v_{yy})\,dx\,dy=\lambda\int_\Omega uv\,dx\,dy.$$

In the interior this implies $\Delta^2u=\lambda u$, where $\Delta^2=\Delta\circ\Delta$. The interior equation by itself does not impose the free edge. The nodal lines in this model are the zeros of the fourth-order plate mode; the model does not identify them with the nodal lines of a Dirichlet membrane.

## Depends on

- [Smooth bounded domain](../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/is-smooth-bounded-domain.md): take the ambient space to be the Euclidean plane. Smoothness of the boundary does not prescribe either trace of a variation.
- [Hessian matrix](../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md): the bending density uses all four entries of the spatial Hessian, rather than the square of its trace.
- [Squared Hessian energy of a scalar field](../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/value-constrained-hessian-energy/squared-hessian-energy-of-a-scalar-field.md): with $n=2$ the bending integral is twice that functional, and every smooth variation on $\overline\Omega$ is admissible here.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): in orthonormal plane coordinates the Laplacian is the sum of the two pure second derivatives.

## Proof depends on

- [Strict derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): differentiate the two quadratic terms along $u+tv$ and cancel their common factor two. This yields the integral identity without any integration by parts or boundary restriction.
- [Integration by parts on `ℝⁿ`](../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md): for an interior test integrate each Hessian term by parts twice. A cutoff equal to one near its compact support permits the whole-space formula.
- [Symmetry of the Hessian](../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-symmetric.md): commute the mixed derivatives of the smooth field to identify the bulk coefficient as $u_{xxxx}+2u_{xxyy}+u_{yyyy}-\lambda u$.
- [Extension lemma for smooth functions](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): if the continuous bulk coefficient were nonzero at a point, the square of a smooth cutoff equal to one nearby and supported in a region of fixed strict sign would detect it.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=390), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.3.2, Remark 13.3.3, printed p. 380, (13.3.8)–(13.3.9): the Chladni plate eigen-equation and the stationary integral without imposed boundary data. The displayed bilinear identity writes out this first variation. For the counting of mixed Hessian entries see §10.4.5, Example 10.4.6, (10.4.33), p. 316.
