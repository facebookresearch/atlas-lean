# Antonov's gravothermal catastrophe theorem

A self-gravitating gas or star cluster confined in a spherical adiabatic container has no equilibrium of maximal entropy when it is too large for its energy, and isothermal spheres with too large a density contrast are saddle points rather than maxima of entropy. Such systems can undergo core collapse after perturbation.

Setting: A mass $M$ of self-gravitating ideal gas, or point stars described by a distribution function, is enclosed by a rigid, adiabatic spherical wall of radius $r_e$, with fixed total energy $E<0$. Equilibria that extremize the Boltzmann entropy at fixed $M$ and $E$ are isothermal spheres with velocity dispersion $\sigma^2$ and density $\rho=\rho_0e^{-\psi}$, where $r=\xi\ell$, $\ell^2=\sigma^2/(4\pi G\rho_0)$ and

$$
\frac{1}{\xi^2}\frac{d}{d\xi}\left(\xi^2\frac{d\psi}{d\xi}\right)=e^{-\psi},\qquad \psi(0)=\psi'(0)=0.
$$

The wall sits at $\xi_e=r_e/\ell$; define $v_e=\xi_e\psi'(\xi_e)$, $u_e=\xi_ee^{-\psi(\xi_e)}/\psi'(\xi_e)$, the density contrast $\mathcal D=e^{\psi(\xi_e)}$ and the dimensionless energy $\lambda=-r_eE/(GM^2)=\frac{1}{v_e}\left(\frac32-u_e\right)$.

**Theorem (Antonov 1962; Lynden-Bell–Wood 1968).**

1. If $\lambda>\lambda_{\max}\approx0.335$, the entropy has no critical point at fixed $M$ and $E$, so no equilibrium exists.
2. Along the isothermal sequence, $\lambda$ increases with $\mathcal D$ up to its maximum $\lambda_{\max}$ at a critical density contrast $\mathcal D_{\mathrm{crit}}\approx709$; isothermal spheres with $\mathcal D<\mathcal D_{\mathrm{crit}}$ are local entropy maxima, and those with $\mathcal D>\mathcal D_{\mathrm{crit}}$ are not local entropy maxima.
3. For a system in contact with a heat bath (fixed temperature), the corresponding loss of stability occurs at $\mathcal D\approx32.1$.

## Depends on

- [Flat rotation curve and the singular isothermal sphere](flat-rotation-curve-and-the-singular-isothermal-sphere.md)
- [Lane–Emden equation](../stellar-structure/lane-emden-equation.md)

## Proof depends on

- [Lane–Emden equation](../stellar-structure/lane-emden-equation.md)

## Expansion

1. Maximize $S=-\iint f\ln f$ at fixed mass and energy in the box, and show critical points are Maxwellian in velocity with Boltzmann density, i.e. isothermal spheres.
2. Reduce hydrostatic equilibrium to the Emden equation and establish existence, uniqueness and asymptotics of its regular solution.
3. Use the virial theorem with wall pressure, $2K+W=4\pi r_e^3\rho_e\sigma^2$, to derive $\lambda=\frac{1}{v_e}(\frac32-u_e)$.
4. Study the curve $\xi_e\mapsto(\lambda,\mathcal D)$ via the homology invariants $(u,v)$, locate its first turning point $\lambda_{\max}\approx0.335$ at $\mathcal D=\mathcal D_{\mathrm{crit}}\approx709$, and conclude nonexistence beyond it.
5. Compute the second variation of entropy, and use the turning-point (Poincaré linear series) argument to show loss of maximality at the first turning point.
6. Repeat with the free energy at fixed temperature to obtain $\mathcal D\approx32.1$.

## Sources

- V. A. Antonov, "Most probable phase distribution in spherical star systems and conditions for its existence," in Dynamics of Star Clusters, IAU Symposium 113 (1985), English translation of Vestnik Leningradskogo Universiteta 7 (1962), 135. DOI: 10.1017/S007418090014776X.
- D. Lynden-Bell and R. Wood, "The gravo-thermal catastrophe in isothermal spheres and the onset of red-giant structure for stellar systems," Monthly Notices of the Royal Astronomical Society 138 (1968), 495–525. DOI: 10.1093/mnras/138.4.495.
- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9. Section 7.3 "The thermodynamics of self-gravitating systems" (negative heat capacity and the gravothermal catastrophe).
