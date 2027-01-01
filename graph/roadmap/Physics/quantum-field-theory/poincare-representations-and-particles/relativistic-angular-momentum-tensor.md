# Relativistic angular momentum tensor and the Poincaré Lie algebra

Landau and Lifshitz (§§14, 32 (not read; unverified)) and Weinberg (Vol. I, §2.4 (not read; unverified)) define the relativistic angular momentum tensor $M^{\mu\nu}$ and state that it is conserved, shifts by $-a^\mu P^\nu + a^\nu P^\mu$ under translation by $a$, and spans the Poincaré algebra with $P^\mu$.

**Conventions.** Minkowski space $\mathbb{R}^{1,3}$ has coordinates $x = (x^0, x^1, x^2, x^3)$, with $x^0 = t$ and $c = 1$, and metric $\eta = \operatorname{diag}(+1, -1, -1, -1)$. Indices are raised and lowered with $\eta$, so $x_\mu = \eta_{\mu\nu} x^\nu$, $\partial^\mu = \eta^{\mu\nu} \partial_\nu$ and $a \cdot b = a^\mu b_\mu$. Repeated indices are summed over $0, 1, 2, 3$; Latin indices $j, k$ run over $1, 2, 3$. The same conventions hold on every page of this folder.

**Classical definition.** Let $T^{\mu\nu}$ be a $C^1$ real tensor field on $\mathbb{R}^{1,3}$ that is

- symmetric, $T^{\mu\nu} = T^{\nu\mu}$;
- conserved, $\partial_\mu T^{\mu\nu} = 0$;
- spatially compactly supported: for every bounded interval $J \subset \mathbb{R}$ there is $R > 0$ with $T^{\mu\nu}(t, \mathbf{x}) = 0$ whenever $t \in J$ and $|\mathbf{x}| > R$.

The **total four-momentum** and the **relativistic angular momentum tensor** of the system, about the origin and at time $t$, are

$$
P^\nu(t) = \int_{\mathbb{R}^3} T^{0\nu}(t, \mathbf{x})\, d^3x, \qquad M^{\mu\nu}(t) = \int_{\mathbb{R}^3} \left( x^\mu T^{0\nu}(t, \mathbf{x}) - x^\nu T^{0\mu}(t, \mathbf{x}) \right) d^3x,
$$

where $x = (t, \mathbf{x})$ inside the integral. Landau and Lifshitz (§§14 and 32 (not read; unverified)) state:

1. **Antisymmetry:** $M^{\mu\nu}(t) = -M^{\nu\mu}(t)$, so $M$ has the six independent components $M^{jk}$ (angular momentum) and $M^{0k}$ (mass-centre moment).
2. **Conservation:** $P^\nu(t)$ and $M^{\mu\nu}(t)$ do not depend on $t$.
3. **Change of origin:** for $a \in \mathbb{R}^{1,3}$, the tensor computed about the origin $a$, that is with $x^\mu$ replaced by $x^\mu - a^\mu$ in the integrand, is

$$
M'^{\mu\nu} = M^{\mu\nu} - a^\mu P^\nu + a^\nu P^\mu .
$$

**Poincaré Lie algebra.** Let $U$ be a strongly continuous unitary representation of the universal cover $\widetilde{\mathcal{P}}_+^\uparrow = \mathbb{R}^{1,3} \rtimes \mathrm{SL}(2, \mathbb{C})$ of the restricted Poincaré group on a Hilbert space, with self-adjoint generators $P^\mu$ and $M^{\mu\nu} = -M^{\nu\mu}$ fixed by

$$
U(a, 1) = e^{i P \cdot a}, \qquad U(0, A_\omega(s)) = \exp\!\big(-\tfrac{i}{2}\, s\, \omega_{\mu\nu} M^{\mu\nu}\big) \quad (s \in \mathbb{R}),
$$

for every real antisymmetric $\omega_{\mu\nu}$, where $s \mapsto A_\omega(s)$ is the one-parameter subgroup of $\mathrm{SL}(2, \mathbb{C})$ covering the Lorentz transformations $\Lambda(s) = \exp(s\, \omega)$, with $(\omega)^\mu{}_\nu = \eta^{\mu\rho} \omega_{\rho\nu}$. These are the conventions in which the representation $(U(a, \Lambda) f)(x) = f(\Lambda^{-1}(x - a))$ on scalar functions has generators $P^\mu = i \partial^\mu$ and $M^{\mu\nu} = i(x^\mu \partial^\nu - x^\nu \partial^\mu)$. Weinberg (Vol. I, §2.4 (not read; unverified)) and Peskin and Schroeder (§3.1 (not read; unverified)) state that on the Gårding domain of $U$, a common invariant dense core for all generators, they satisfy

$$
[P^\mu, P^\nu] = 0, \qquad [P^\mu, M^{\rho\sigma}] = i\left(\eta^{\mu\rho} P^\sigma - \eta^{\mu\sigma} P^\rho\right),
$$

$$
[M^{\mu\nu}, M^{\rho\sigma}] = i\left(\eta^{\nu\rho} M^{\mu\sigma} - \eta^{\mu\rho} M^{\nu\sigma} - \eta^{\nu\sigma} M^{\mu\rho} + \eta^{\mu\sigma} M^{\nu\rho}\right),
$$

the commutation relations of the Poincaré Lie algebra $\mathfrak{iso}(1,3) = \mathbb{R}^{1,3} \rtimes \mathfrak{so}(1,3)$.

## Depends on

- [The Lorentz group](../../../LinearAlgebra/bilinear-and-quadratic-forms/lorentz-transformations/lorentz-group.md)

## Proof depends on

None.

## Sources

- L. D. Landau and E. M. Lifshitz, *The Classical Theory of Fields*, 4th ed., Course of Theoretical Physics Vol. 2, Pergamon Press, 1975, §§14 and 32 (not read; unverified).
- M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, Addison-Wesley, 1995, §3.1 (metric $(+,-,-,-)$) (not read; unverified).
- S. Weinberg, *The Quantum Theory of Fields, Vol. I: Foundations*, Cambridge University Press, 1995, §2.4 (metric $(-,+,+,+)$) (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 18 (not read; unverified).
