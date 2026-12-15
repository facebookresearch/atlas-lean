# Golse–Saint-Raymond weak Navier–Stokes–Fourier limit

Under the incompressible Navier–Stokes scaling, macroscopic moments of renormalized Boltzmann solutions relative to a global Maxwellian are weakly compact, and every limit point is a weak solution of the incompressible Navier–Stokes–Fourier system.

Assume the collision hypotheses (H1)–(H2), almost-everywhere nonnegative measurable initial data, and

$$
H(F_\varepsilon^{\mathrm{in}}\mid M)\le C^{\mathrm{in}}\varepsilon^2.
$$

Assume also that there are divergence-free fields $u_\varepsilon^{\mathrm{in}}\in L^2(\mathbb R^3;\mathbb R^3)$ such that, for every divergence-free $\varphi\in C_c^\infty(\mathbb R^3;\mathbb R^3)$,

$$
\int_{\mathbb R^3}u_\varepsilon^{\mathrm{in}}\cdot\varphi\,dx
 =\frac1\varepsilon\int_{\mathbb R^3}\int_{\mathbb R^3}
  vF_\varepsilon^{\mathrm{in}}\cdot\varphi\,dv\,dx,
$$

and

$$
u_\varepsilon^{\mathrm{in}}\rightharpoonup u^{\mathrm{in}}
\quad\text{in }L^2(\mathbb R^3;\mathbb R^3),
$$

and

$$
\frac1\varepsilon\int_{\mathbb R^3}
 \left(\frac{|v|^2}{5}-1\right)
 \bigl(F_\varepsilon^{\mathrm{in}}-M\bigr)\,dv
 \rightharpoonup\theta^{\mathrm{in}}
\quad\text{in }L^2(\mathbb R^3).
$$

Let $F_\varepsilon$ be corresponding renormalized solutions relative to $M$ that satisfy the relative-entropy inequality. Then

$$
\left(
\frac1\varepsilon\int_{\mathbb R^3}vF_\varepsilon\,dv,
\frac1\varepsilon\int_{\mathbb R^3}
 \left(\frac{|v|^2}{3}-1\right)F_\varepsilon\,dv
\right)
$$

is relatively compact in weak $L^1_{\mathrm{loc}}(dt\,dx)$. Every limit point is a weak Navier–Stokes–Fourier solution with initial data $(u^{\mathrm{in}},\theta^{\mathrm{in}})$ and coefficients

$$
\nu=\frac1{10}\langle A:\mathcal LA\rangle,
\qquad
\kappa=\frac2{15}\langle B\cdot\mathcal LB\rangle.
$$

## Depends on

- [Navier–Stokes-scaled renormalized Boltzmann solutions relative to a Maxwellian](navier-stokes-scaled-renormalized-solutions-relative-to-maxwellian.md): the kinetic solution notion and the relative-entropy inequality
- [Navier–Stokes–Fourier weak and Leray solutions](navier-stokes-fourier-weak-and-leray-solutions.md): the limiting weak-solution notion
- [Linearized collision operator, Burnett functions, and transport coefficients](linearized-collision-operator-burnett-functions-and-transport-coefficients.md): (H1)–(H2), $\nu$, and $\kappa$

## Proof depends on

- [Entropy controls for the flat-sharp decomposition](entropy-controls-for-flat-sharp-decomposition.md): Propositions 2.1–2.2
- [Compactness and infinitesimal-Maxwellian estimates for the bounded-kernel limit](bgl-compactness-and-infinitesimal-maxwellian-limit.md): weak kinetic compactness and identification of the limit
- [Vanishing conservation defects of the flat fluctuation](vanishing-conservation-defects-of-flat-fluctuation.md): limiting momentum and energy balances
- [Diffusive flux limit for flat Boltzmann fluctuations](diffusive-flux-limit-for-flat-boltzmann-fluctuations.md): viscous and thermal fluxes
- [Strong compactness of projected velocity and Boussinesq temperature](strong-compactness-of-projected-velocity-and-boussinesq-temperature.md): Lemma 5.6 and the bounds (5.35)
- [Projected convection-flux limit for flat Boltzmann fluctuations](projected-convection-flux-limit-for-flat-boltzmann-fluctuations.md): nonlinear convection fluxes

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, Theorem 1.6 and §5.3, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
