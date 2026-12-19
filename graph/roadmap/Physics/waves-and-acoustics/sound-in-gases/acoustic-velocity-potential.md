# Velocity potential for linear sound in three dimensions

Consider a uniform ideal gas at rest with density $\rho_0>0$, pressure $p_0>0$ and adiabatic sound speed $c>0$. Neglect viscosity, heat transfer and external forces. On an open region $\Omega\subseteq\mathbb R^3$ and an open time interval $I$ containing zero, let the density change $\rho_1$, pressure change $p_1$ and velocity $\mathbf u$ be real, jointly $C^1$ fields satisfying the linear acoustic equations without sources:

$$
\partial_t\rho_1+\rho_0\nabla\cdot\mathbf u=0,\qquad
\rho_0\partial_t\mathbf u=-\nabla p_1,\qquad p_1=c^2\rho_1.
$$

Suppose $\mathbf u(x,0)=\nabla\phi_0(x)$ for a single-valued real $C^2$ function $\phi_0$ on $\Omega$. Then the potential

$$
\phi(x,t)=\phi_0(x)-\frac{1}{\rho_0}\int_0^t p_1(x,s)\,ds
$$

satisfies, throughout $\Omega\times I$,

$$
\mathbf u=\nabla\phi,\qquad p_1=-\rho_0\partial_t\phi,\qquad
\partial_t^2\phi=c^2\Delta\phi.
$$

Here the gradient, divergence and Laplacian act on space alone.

## Depends on

- [Speed of sound in an ideal gas](speed-of-sound-in-an-ideal-gas.md): the adiabatic coefficient at equilibrium.
- [Linearized acoustic equations](../acoustic-helmholtz-and-radiation/linearized-acoustic-helmholtz-equation.md): set both sources to zero.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Divergence of a vector field](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md): spatial divergence at fixed time.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Euclidean Laplacian in an orthonormal basis](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): the parameter is $x$.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the velocity derivative componentwise, reversing endpoints for $t<0$.
- [Derivative with respect to the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 285 (1)–(6), p. 489, and Art. 287 (1)–(4), pp. 492–493. The potential here is the negative of Lamb's; $p_1$ denotes his $\kappa s$. The differentiability assumptions specify a classical reading of his integration and elimination.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf#page=154), Cambridge lecture notes, PDF dated 10 June 2026, §4.4.4, pp. 150–151, (4.67)–(4.71): equilibrium and first-order adiabatic equations.
- S. W. Rienstra and A. Hirschberg, [*An Introduction to Acoustics*](https://sjoerdr.win.tue.nl/papers/boek.pdf#page=22), Eindhoven University of Technology, 6 September 2026, §2.2.1, (2.14)–(2.19), pp. 13–14: the sign convention for the potential and pressure.
