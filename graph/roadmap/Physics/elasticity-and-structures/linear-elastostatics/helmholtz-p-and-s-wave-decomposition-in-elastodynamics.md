# Helmholtz decomposition of isotropic elastodynamic waves into P and S waves

Writing a $C^3$ elastic displacement as $\mathbf{u} = \nabla\phi + \nabla\times\boldsymbol{\psi}$ ($\nabla\cdot\boldsymbol{\psi} = 0$) decouples the homogeneous Navier–Cauchy equation into two wave equations: irrotational P-waves at speed $c_P = \sqrt{(\lambda+2\mu)/\rho}$ and solenoidal S-waves at speed $c_S = \sqrt{\mu/\rho}$.

**Theorem.** Let $\rho > 0$, $\mu > 0$, and $3\lambda + 2\mu > 0$ (so $\lambda + 2\mu > \frac{4}{3}\mu > 0$), and define the longitudinal (P-wave) and transverse (S-wave) elastic wave speeds

$$
c_P = \sqrt{\frac{\lambda + 2\mu}{\rho}}, \qquad c_S = \sqrt{\frac{\mu}{\rho}}, \qquad \text{so } c_P > \sqrt{\frac{4}{3}}\,c_S > c_S > 0.
$$

**1. Decoupling of dilatation and rotation.** If $\mathbf{u} \in C^3(\Omega\times J;\mathbb{R}^3)$ solves the source-free ($\mathbf{f} = \mathbf{0}$) Navier–Cauchy equation on an open set $\Omega \subseteq \mathbb{R}^3$, then its scalar dilatation $\vartheta = \nabla\cdot\mathbf{u}$ and vector rotation $\boldsymbol{\Omega} = \nabla\times\mathbf{u}$ satisfy the decoupled scalar and vector wave equations

$$
\frac{\partial^2\vartheta}{\partial t^2} = c_P^2\Delta\vartheta, \qquad \frac{\partial^2\boldsymbol{\Omega}}{\partial t^2} = c_S^2\Delta\boldsymbol{\Omega}.
$$

**2. Lamé–Helmholtz potential representation.** Conversely, if $\phi \in C^3(\Omega\times J;\mathbb{R})$ and $\boldsymbol{\psi} \in C^3(\Omega\times J;\mathbb{R}^3)$ satisfy

$$
\frac{\partial^2\phi}{\partial t^2} = c_P^2\Delta\phi, \qquad \frac{\partial^2\boldsymbol{\psi}}{\partial t^2} = c_S^2\Delta\boldsymbol{\psi}, \qquad \nabla\cdot\boldsymbol{\psi} = 0,
$$

then $\mathbf{u} = \nabla\phi + \nabla\times\boldsymbol{\psi}$ solves the source-free Navier–Cauchy equation on $\Omega\times J$. In particular, any harmonic plane wave $\mathbf{u} = \mathbf{A}\cos(\mathbf{k}\cdot\mathbf{x} - \omega t)$ ($\mathbf{k} \ne \mathbf{0}$, $\mathbf{A} \ne \mathbf{0}$) solves the Navier–Cauchy equation iff either $\mathbf{A} \parallel \mathbf{k}$ with $\omega^2 = c_P^2|\mathbf{k}|^2$ (longitudinal P-wave) or $\mathbf{A} \perp \mathbf{k}$ with $\omega^2 = c_S^2|\mathbf{k}|^2$ (transverse S-wave).

## Context

Connects the three-dimensional Navier–Cauchy PDE to the algebraic P- and S-wave speed formulas used in seismology and solid-state acoustics.

## Depends on

- [Navier–Cauchy equation of linear isotropic elastodynamics](navier-cauchy-equation-of-isotropic-elastodynamics.md)
- [Squared P-wave speed of an isotropic elastic solid](../../../EarthScience/solid-earth-geophysics/p-and-s-wave-speeds/elastic-p-wave-speed-sq.md)
- [Squared S-wave speed of an isotropic elastic solid](../../../EarthScience/solid-earth-geophysics/p-and-s-wave-speeds/elastic-s-wave-speed-sq.md)
- [P waves are faster than S waves](../../../EarthScience/solid-earth-geophysics/p-and-s-wave-speeds/elastic-p-faster-than-s.md)

## Proof depends on

- [Navier–Cauchy equation of linear isotropic elastodynamics](navier-cauchy-equation-of-isotropic-elastodynamics.md)
- [P waves are faster than S waves](../../../EarthScience/solid-earth-geophysics/p-and-s-wave-speeds/elastic-p-faster-than-s.md)

## Expansion

Taking the divergence of the curl–div Navier–Cauchy equation annihilates the curl term and gives $\partial_{tt}\vartheta = c_P^2\Delta\vartheta$; taking the curl annihilates the gradient term and uses $\nabla\times(\nabla\times\Omega) = -\Delta\Omega$ (from $\nabla\cdot\boldsymbol{\Omega} = 0$) to give $\partial_{tt}\boldsymbol{\Omega} = c_S^2\Delta\boldsymbol{\Omega}$. Substituting $\mathbf{u} = \nabla\phi + \nabla\times\boldsymbol{\psi}$ directly yields

$$
\nabla\big(\rho\partial_{tt}\phi - (\lambda+2\mu)\Delta\phi\big) + \nabla\times\big(\rho\partial_{tt}\boldsymbol{\psi} - \mu\Delta\boldsymbol{\psi}\big) = \mathbf{0}.
$$

## Sources

- J. D. Achenbach, *Wave Propagation in Elastic Solids* (North-Holland, 1973), Chapter 2, Sections 2.6–2.7, [ScienceDirect](https://doi.org/10.1016/B978-0-7204-0325-1.X5001-2).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed. (University Science Books, 2002), Chapter 4, Section 4.1.
