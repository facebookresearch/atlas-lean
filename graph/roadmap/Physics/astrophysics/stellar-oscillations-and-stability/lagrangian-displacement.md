# Linear perturbations from a Lagrangian displacement

Let $x_\epsilon(a,t)$ be a smooth family of orientation-preserving fluid maps in three dimensions, diffeomorphisms from an open label domain onto their images at each time $t$. Write $F_\epsilon=D_a x_\epsilon$ and $J_\epsilon=\det F_\epsilon>0$. Suppose the flows have common material data: specific entropy $s_*$, mass density $\rho_*>0$ and divergence-free magnetic field $B_*$ in label coordinates. The ideal magnetohydrodynamic transport laws at $x_\epsilon(a,t)$ are

$$
s_\epsilon=s_*,\qquad \rho_\epsilon=\frac{\rho_*}{J_\epsilon},\qquad
B_\epsilon=\frac{F_\epsilon B_*}{J_\epsilon},\qquad u_\epsilon=\partial_t x_\epsilon.
$$

Take the same smooth pressure law $p=p(\rho,s)>0$ in each flow. Omit the subscript at $\epsilon=0$, and define the displacement by $\xi(x(a,t),t)=\partial_\epsilon x_\epsilon(a,t)|_{\epsilon=0}$. For any smooth field $q_\epsilon$, let $\Delta q$ denote its derivative at zero following the same label and $\delta q$ its derivative at fixed spatial position, both at fixed time. Write $D_t=\partial_t+u\cdot\nabla$ and $\Gamma_1=(\partial\ln p/\partial\ln\rho)_s$.

**Theorem.** At every interior point the first variations satisfy

$$
\begin{aligned}
\Delta s &=0, & \Delta u &=D_t\xi,\\
\Delta\rho &=-\rho\,\nabla\cdot\xi, & \Delta p &=-\Gamma_1p\,\nabla\cdot\xi,\\
\Delta B &=(B\cdot\nabla)\xi-B\,\nabla\cdot\xi, &
\delta q &=\Delta q-(\xi\cdot\nabla)q.
\end{aligned}
$$

## Depends on

- [Smoothness on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) — regularity of the maps and fields.
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) — the adiabatic exponent convention.
- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md) — the deformation gradient.
- [Determinant of a linear map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md) — the volume factor.
- [Divergence](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/div.md) — the trace of a spatial derivative.
- [Coordinate derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md) — the components of the field derivatives.

## Proof depends on

- [Chain rule](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md) — differentiation along a moving element.
- [Derivative of the logarithm on the positive half-line](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/planar-first-integrals-by-integrating-factors/derivative-of-log-abs-on-half-lines.md) — logarithmic pressure and density derivatives.
- [Jacobi's formula for a left multiple](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/det-of-mul.md) — the variation of the Jacobian determinant.
- [Symmetry of mixed partials](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md) — interchange of the variation and the label or time derivative.
- [Product rule](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md) — differentiation of products of components.

## Sources

- [G. I. Ogilvie, *Astrophysical fluid dynamics*, J. Plasma Phys. 82 (2016), 205820301, accepted manuscript, §2.7 (2.16), §§10.1–10.3 (10.1)–(10.16), §10.5 (10.30)–(10.37), §10.6 (10.40) and §10.7 (10.50)–(10.59)][ogilvie2016afd]. The variations here denote the coefficients of first order in the displacement parameter.

[ogilvie2016afd]: https://arxiv.org/abs/1604.03835v1
