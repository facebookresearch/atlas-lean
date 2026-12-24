# Schwarzschild's energy test for a spherical star

Consider a nonrotating, nonmagnetic, self-gravitating star at rest in the ball $V=\{x\in\mathbb R^3:|x|<R\}$, $R>0$. The radial density $\rho$ and pressure $p$ are positive inside and vanish continuously at the surface. They and the positive, bounded first adiabatic exponent $\Gamma_1$ are smooth inside, with a regular centre. For $0<r=|x|<R$, let $G>0$ be Newton's constant and assume hydrostatic balance:

$$
p'(r)=-\rho(r)g(r),\qquad g(r)=\frac{G}{r^2}\int_0^r4\pi s^2\rho(s)\,ds.
$$

Define the squared buoyancy frequency, which can have either sign, by

$$
N^2(r)=g(r)\left(\frac{1}{\Gamma_1(r)}\frac{d\ln p}{dr}-\frac{d\ln\rho}{dr}\right).
$$

Use the admissibility, boundary and evolution hypotheses of the [static energy principle](static-mhd-energy-principle.md). Require bounded displacements and first derivatives at the surface, convergence of the integrals below and admissibility of all smooth displacements compactly supported inside $V$. For a trial displacement $\xi$ write $\xi_r=\xi\cdot x/r$ and $\delta p=-\Gamma_1p\,\nabla\cdot\xi-\xi\cdot\nabla p$. Let $\phi_\xi$ be the decaying solution of $\nabla^2\phi_\xi=-4\pi G\nabla\cdot(\rho\xi)$ in all space, with $\rho=0$ outside the star.

**Theorem.** The potential-energy change is given by

$$
2W[\xi]=\int_V\left(\frac{|\delta p|^2}{\Gamma_1p}+\rho N^2|\xi_r|^2\right)d^3x
-\frac{1}{4\pi G}\int_{\mathbb R^3}|\nabla\phi_\xi|^2\,d^3x.
$$

If $N^2<0$ on a nonempty open interval in $(0,R)$, there is a real admissible displacement with nonzero radial component supported in that interval, $\delta p=0$ and $W[\xi]<0$. The star is then linearly unstable in the sense of the energy principle.

## Depends on

- [Static MHD energy principle](static-mhd-energy-principle.md) — the trial space, potential energy and meaning of instability.
- [Lagrangian displacement](lagrangian-displacement.md) — Eulerian pressure and density perturbations.
- [Enclosed mass](../ideal-white-dwarf-mass-scaling/mass.md) — the radial mass integral.
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) — logarithmic gradients of the equilibrium profiles.
- [Test functions](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md) — compactly supported smooth components.

## Proof depends on

- [Divergence theorem](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md) — the pressure boundary term.
- [Green's first identity](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md) — the gravitational integral.
- [Poisson equation for a compactly supported volume source](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/newtonian-potentials-of-volume-sources/poisson-equation-for-a-compactly-supported-volume-source.md) — the Newtonian potential of a smooth localized density perturbation.
- [Derivative of the logarithm on the positive half-line](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/planar-first-integrals-by-integrating-factors/derivative-of-log-abs-on-half-lines.md) — derivatives of the logarithmic profiles.
- [Smooth separation of disjoint closed sets](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/smooth-partition-of-unity/smooth-separation-of-disjoint-closed-sets.md) — smooth localization.
- [Symmetry of mixed partials](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md) — commutation of second derivatives.
- [Product rule](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md) — spatial derivatives of products.
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md) — comparison of integrable energy densities.

## Sources

- [G. I. Ogilvie, *Astrophysical fluid dynamics*, J. Plasma Phys. 82 (2016), 205820301, accepted manuscript, §§11.1–11.2, (11.6), (11.9), (11.18)–(11.26) and the discussion of negative buoyancy frequency squared on p. 64][ogilvie2016afd].

[ogilvie2016afd]: https://arxiv.org/abs/1604.03835v1
