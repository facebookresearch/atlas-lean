# Gradient and divergence in a displacement-field action

Let $u(t,x)\in\mathbb R^3$ be a smooth displacement on a bounded spatial region over a finite time interval, and $f$ a smooth vector load. Use constants $\rho>0$, $a,b>0$, and let $|Du|^2=\sum_{i,j}(\partial_j u_i)^2$. For the action with density

$$\mathcal L=\tfrac12\rho|u_t|^2-\tfrac12 a|Du|^2-\tfrac12 b(\operatorname{div}u)^2+f\cdot u,$$

stationarity under all smooth variations supported in the spacetime interior is equivalent to

$$\rho u_{tt}=a\Delta u+b\nabla(\operatorname{div}u)+f,$$

where $\Delta$ acts componentwise. The momentum density is $\pi=\rho u_t$ and the Hamiltonian density, evaluated at that velocity, is

$$\pi\cdot u_t-\mathcal L=\tfrac12\rho|u_t|^2+\tfrac12 a|Du|^2+\tfrac12 b(\operatorname{div}u)^2-f\cdot u.$$

The full displacement gradient is used here. The formula does not identify this density pointwise with one defined by the symmetric strain, nor does the interior variation specify tractions.

## Depends on

- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md): the spatial displacement gradient has entries indexed by component and coordinate direction.
- [Divergence of a vector field](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md): the divergence is the trace of the displacement gradient, not its matrix norm.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): take the Euclidean Laplacian of each component.

## Proof depends on

- [Strict derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): vary each of the three squares along $u+sv$. The velocity derivative is $\rho u_t$; subtracting the Lagrangian from $\rho|u_t|^2$ gives the Hamiltonian density.
- [Integration by parts on `ℝⁿ`](../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md): integrate by parts with a compactly supported variation. The term $-a\sum_{ij}\partial_j u_i\,\partial_j v_i$ gives the componentwise Laplacian, while $-b\operatorname{div}u\,\operatorname{div}v$ gives the gradient of the divergence. The time term gives $-\rho u_{tt}$.
- [Extension lemma for smooth functions](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): test one component at a time with the square of a local cutoff: a continuous nonzero residual would have fixed strict sign on some neighborhood.

## Related topics

- [Neumann energy balance and uniqueness for linear isotropic elastodynamics](elastodynamic-energy-balance-and-uniqueness.md): the Neumann balance uses symmetric strain and Cauchy stress, with a boundary-work term; it is not the same local gradient density.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=331), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.2, (10.5.19)–(10.5.22), p. 320, and Example 10.5.4, (10.5.30)–(10.5.32), p. 321. The ordered sum of squared spatial derivatives in the density is specified again in §14.1.2, Example 14.1.2, (14.1.14)–(14.1.15), pp. 395–396, for the unit-density unforced equation.
