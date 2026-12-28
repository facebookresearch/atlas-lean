# Energy principle for static ideal MHD

Consider linear adiabatic displacements of an isolated, self-gravitating body at rest in ideal magnetohydrodynamics. Let $G>0$ be Newton's constant, $\mu_0>0$ the magnetic permeability, $\rho$ the density, $p$ the pressure, $B$ the magnetic field and $\Phi$ the equilibrium potential. Assume

$$
\nabla^2\Phi=4\pi G\rho,\qquad \nabla\cdot B=0,\qquad
\nabla\cdot T=\rho\nabla\Phi,\qquad
T=-\left(p+\frac{|B|^2}{2\mu_0}\right)I+\frac{B\otimes B}{\mu_0}.
$$

The body is bounded, with $\rho,p>0$ inside. In the force-free exterior $\rho=p=0$. Write $K=\Gamma_1p$ for the adiabatic bulk modulus inside, with $\Gamma_1$ the first adiabatic exponent, and put $K=0$ outside. Set $P=p+|B|^2/(2\mu_0)$. With $\delta_{ij}$ the Kronecker symbol, define

$$
\begin{aligned}
C_{ijkl}={}&\left(K-p+\frac{|B|^2}{2\mu_0}\right)\delta_{ij}\delta_{kl}
+P\delta_{il}\delta_{jk}\\
&+\frac{B_jB_l\delta_{ik}-B_iB_j\delta_{kl}-B_kB_l\delta_{ij}}{\mu_0}.
\end{aligned}
$$

For a displacement $\xi$, let $\phi_\xi$ be the gravitational potential perturbation vanishing at infinity. Define the linear acceleration $F$ by the following equations, with repeated indices summed from 1 to 3 and $\partial_i=\partial/\partial x_i$:

$$
\begin{aligned}
\nabla^2\phi_\xi &=-4\pi G\nabla\cdot(\rho\xi),\\
\rho(F\xi)_i &=-\rho\partial_i\phi_\xi-\rho\xi_j\partial_i\partial_j\Phi
+\partial_j(C_{ijkl}\partial_l\xi_k).
\end{aligned}
$$

The second equation imposes a constraint where $\rho=0$. Use the mass inner product and potential-energy change

$$
\langle\eta,\xi\rangle_\rho=\int_{\mathbb R^3}\rho\,\overline\eta\cdot\xi\,d^3x,
\qquad \|\xi\|_\rho^2=\langle\xi,\xi\rangle_\rho,\qquad
W[\xi]=-\tfrac12\langle\xi,F\xi\rangle_\rho.
$$

Take a real linear space of admissible displacements, complexified for normal modes, with positive mass norm for each nonzero member. Assume piecewise smooth fields on smooth regions, finite integrals, $\phi_\xi=O(|x|^{-1})$ at infinity, and interface conditions and decay such that integration by parts in both field equations for any pair of admissible displacements has no net boundary terms. Assume the initial-value problem $\ddot\xi=F\xi$ admits classical solutions for all $t\ge0$ for admissible initial displacement and velocity, with $\xi,\dot\xi$ admissible, twice differentiable motion in the mass norm and valid differentiation of the energy pairings.

**Theorem.** There is a real solution with $\|\xi(t)\|_\rho\ge c e^{\sigma t}$ for some $c,\sigma>0$ and all $t\ge0$ if and only if some real admissible trial displacement $\eta$ has $W[\eta]<0$. In fact, for such a trial, $\sigma=\sqrt{-2W[\eta]}/\|\eta\|_\rho$ and initial data $(\eta,\sigma\eta)$ give this bound with $c=\|\eta\|_\rho$.

The real quadratic form in this test is

$$
2W[\xi]=\int_{\mathbb R^3}\left(
-\frac{|\nabla\phi_\xi|^2}{4\pi G}+\rho\,\overline{\xi_i}\xi_j\partial_i\partial_j\Phi
+C_{ijkl}\partial_j\overline{\xi_i}\,\partial_l\xi_k\right)d^3x.
$$

For every nonzero admissible normal mode $\zeta e^{-i\omega t}$, $\omega\in\mathbb C$, its squared frequency is $\omega^2=2W[\zeta]/\|\zeta\|_\rho^2\in\mathbb R$. The trial-displacement criterion does not require a basis of normal modes.

## Depends on

- [Ideal MHD action](ideal-mhd-action.md) — the equilibrium stress tensor.
- [Lagrangian displacement](lagrangian-displacement.md) — the adiabatic exponent and density perturbation.
- [Euclidean Laplacian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md) — the Poisson operator.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) — spatial integrals in the pairings.
- [Complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md) — the modal time factor.

## Proof depends on

- [Divergence theorem](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md) — spatial integration by parts.
- [Green's first identity](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md) — the gravitational field pairing.
- [Symmetry of mixed partials](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md) — symmetry of the potential Hessian.
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) — the mass inner product bound.
- [Derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md) — time derivatives of mass norms squared.
- [Derivative of the logarithm on the positive half-line](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/planar-first-integrals-by-integrating-factors/derivative-of-log-abs-on-half-lines.md) — logarithmic derivatives of positive mass norms squared.
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) — real derivative bounds on finite time intervals.
- [Derivative of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md) — normal-mode time derivatives.

## Sources

- [G. I. Ogilvie, *Astrophysical fluid dynamics*, J. Plasma Phys. 82 (2016), 205820301, accepted manuscript, §2.6 (2.12), §10.6 (10.43)–(10.49) and §11.1 (11.1)–(11.17), pp. 61–63][ogilvie2016afd]. The evolution and boundary regularity are assumptions, not an existence assertion.

[ogilvie2016afd]: https://arxiv.org/abs/1604.03835v1
