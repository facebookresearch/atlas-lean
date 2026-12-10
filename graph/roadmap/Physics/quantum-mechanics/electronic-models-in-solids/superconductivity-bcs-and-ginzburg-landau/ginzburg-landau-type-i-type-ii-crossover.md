# Ginzburg–Landau Type-I/Type-II surface-energy crossover and upper critical field

In the Ginzburg–Landau model of a superconductor, the planar normal–superconducting interface energy changes sign at $\kappa_{\mathrm{GL}} = 1/\sqrt{2}$, separating Type-I ($\kappa_{\mathrm{GL}} < 1/\sqrt{2}$) from Type-II ($\kappa_{\mathrm{GL}} > 1/\sqrt{2}$) behavior, with nucleation field $B_{c2} = \sqrt{2}\kappa_{\mathrm{GL}} B_c$.

**Theorem (Ginzburg–Landau–Abrikosov–Bogomolny).** Consider the Ginzburg–Landau superconductor with $\alpha < 0$, $\beta > 0$, coherence length $\xi_{\mathrm{GL}}$, penetration depth $\lambda_{\mathrm{GL}}$, thermodynamic critical field $B_c = \sqrt{\mu_0\alpha^2/\beta}$, and Ginzburg–Landau parameter $\kappa_{\mathrm{GL}} = \lambda_{\mathrm{GL}}/\xi_{\mathrm{GL}}$.

**1. Linearized upper critical field.** For a bulk superconductor in a uniform applied field $\mathbf{B}_a = B\hat{\mathbf{z}}$ ($B > 0$), the linearized Ginzburg–Landau operator $\frac{1}{2m^*}(-i\hbar\nabla - q^*\mathbf{A}_0)^2\psi = |\alpha|\psi$ (with $\nabla\times\mathbf{A}_0 = B\hat{\mathbf{z}}$) has lowest Landau-level eigenvalue $\frac{\hbar|q^*|B}{2m^*}$, yielding a nontrivial superconducting nucleation mode for $B \le B_{c2}$ where

$$
B_{c2} = \frac{\Phi_0}{2\pi\xi_{\mathrm{GL}}^2} = \sqrt{2}\,\kappa_{\mathrm{GL}}\,B_c, \qquad \Phi_0 = \frac{2\pi\hbar}{|q^*|}.
$$

**2. Sign of the planar domain-wall surface energy.** For a one-dimensional planar interface at applied field $B_a = B_c$ interpolating between the normal state ($\psi = 0, B = B_c$ as $x \to -\infty$) and the Meissner state ($|\psi| = |\psi_0|, B = 0$ as $x \to +\infty$), the excess surface energy per unit area $\sigma_{ns}(\kappa_{\mathrm{GL}})$ is positive for $\kappa_{\mathrm{GL}} < 1/\sqrt{2}$ (Type I), vanishes identically at the Bogomolny self-dual point $\kappa_{\mathrm{GL}} = 1/\sqrt{2}$, and is negative for $\kappa_{\mathrm{GL}} > 1/\sqrt{2}$ (Type II, where $B_{c2} > B_c$ and Abrikosov flux vortices become energetically favorable).

## Context

Umbrella graduate frontier theorem classifying Type-I and Type-II superconductors from the single dimensionless ratio $\kappa_{\mathrm{GL}}$.

## Depends on

- [Ginzburg–Landau free-energy functional and characteristic lengths of a superconductor](ginzburg-landau-superconducting-free-energy.md)

## Proof depends on

- [Ginzburg–Landau free-energy functional and characteristic lengths of a superconductor](ginzburg-landau-superconducting-free-energy.md)
- [Orthonormality of harmonic oscillator eigenstates](../../harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md)

## Expansion

Decompose this umbrella node into three self-contained sub-results: (1) spectrum of the magnetic Landau Hamiltonian $\frac{1}{2m^*}(-i\hbar\nabla - q^*\mathbf{A}_0)^2$ via harmonic-oscillator ladder operators to prove $B_{c2} = \sqrt{2}\kappa_{\mathrm{GL}}B_c$; (2) the dimensionless 1D planar domain-wall ODE system and its first integral (conserved Hamiltonian) at $B_a = B_c$; and (3) the Bogomolny completion-of-squares identity at $\kappa_{\mathrm{GL}} = 1/\sqrt{2}$ proving $\sigma_{ns}(1/\sqrt{2}) = 0$ and strict monotonicity of $\sigma_{ns}(\kappa_{\mathrm{GL}})$ across $1/\sqrt{2}$.

## Sources

- A. A. Abrikosov, "On the magnetic properties of superconductors of the second group", *Soviet Physics JETP* 5, 1174–1182 (1957).
- E. B. Bogomolny, "Stability of classical solutions", *Soviet Journal of Nuclear Physics* 24, 449–454 (1976).
- E. Sandier and S. Serfaty, *Vortices in the Magnetic Ginzburg–Landau Model* (Birkhäuser, 2007), Chapters 1–2, [doi.org](https://doi.org/10.1007/978-0-8176-4550-2).
