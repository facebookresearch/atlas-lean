# The Bernoulli invariant of a magnetised wind

Take the [steady axisymmetric flow](wind-velocity.md) with velocity $u$, density $\rho>0$ and magnetic field $B$. Use cylindrical radius $r>0$, azimuthal direction $e_\phi$ and constant permeability $\mu_0>0$. Assume the momentum equation of ideal MHD,

$$
\rho (u\cdot\nabla)u=-\nabla p-\rho\nabla\Phi+J\times B,
\qquad J=\frac{\nabla\times B}{\mu_0}.
$$

Let pressure $p$, gravitational potential $\Phi$, specific entropy $s$, temperature $T$ and specific enthalpy $h$ be steady axisymmetric $C^1$ scalars. Use adiabatic transport and the thermodynamic identity

$$
u\cdot\nabla s=0,\qquad \nabla h=T\nabla s+\rho^{-1}\nabla p.
$$

No particular gas law is needed. On a magnetic line with nonvanishing poloidal field and mass loading $k\ne0$, let $\omega$ denote the line's angular velocity and $\ell$ its [total specific angular momentum](alfven-lever-arm.md). Write $u_p$ for poloidal velocity and $u_\phi,B_\phi$ for azimuthal components.

**Theorem.** The energy per unit mass transported by the wind,

$$
\varepsilon=\tfrac12 |u|^2+\Phi+h-\frac{r\omega B_\phi}{\mu_0 k},
$$

is constant along the line. Equivalently, an observer corotating at $\omega$ has the Bernoulli constant

$$
\varepsilon-\omega\ell
=\tfrac12 |u_p|^2+\tfrac12 (u_\phi-r\omega)^2+h+\Phi_{\rm eff},
\qquad \Phi_{\rm eff}=\Phi-\tfrac12\omega^2 r^2.
$$

## Depends on

- [Magnetic force in ideal MHD](../ideal-mhd-equilibria-and-waves/ideal-mhd-dynamics.md)
- [Mass loading and rotation of a magnetic line](wind-velocity.md)
- [Specific angular momentum including magnetic stress](alfven-lever-arm.md)

## Proof depends on

- [Entropy along a magnetic line in a wind](wind-entropy.md)
- [Orthogonality of the cross product to its second argument](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/inner-cross-self.md)

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, p. 15, (3.24); §4.2, pp. 20–21, (4.6)–(4.13); §9.7, pp. 54–55, (9.31)–(9.38). The thermal hypothesis uses (4.8) in enthalpy variables, with $h=e+p/\rho$ for specific internal energy $e$.
- R. D. Blandford and D. G. Payne, [*Hydromagnetic flows from accretion discs and the production of radio jets*](https://articles.adsabs.harvard.edu/pdf/1982MNRAS.199..883B), Mon. Not. R. Astron. Soc. 199 (1982), §2.1, p. 887, (2.1)–(2.3), before the similarity ansatz. In their Gaussian units our $k$ corresponds to their loading constant divided by $4\pi$, and $\mu_0$ is replaced by $4\pi$.
- T. Sakurai, [*Magnetic stellar winds: a 2-D generalization of the Weber-Davis model*](https://articles.adsabs.harvard.edu/pdf/1985A%26A...152..121S), Astron. Astrophys. 152 (1985), §3.1, p. 124, (22): the rotating form for polytropic gas in a stellar potential.
