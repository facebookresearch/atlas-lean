# Ginzburg–Landau free-energy functional and characteristic lengths of a superconductor

The gauge-invariant Ginzburg–Landau functional models a superconductor by a complex order parameter $\psi$ minimally coupled to the magnetic vector potential $\mathbf{A}$, defining the coherence length $\xi_{\mathrm{GL}}$, London penetration depth $\lambda_{\mathrm{GL}}$, and parameter $\kappa_{\mathrm{GL}} = \lambda_{\mathrm{GL}}/\xi_{\mathrm{GL}}$.

Let $\Omega \subseteq \mathbb{R}^3$ be a smooth bounded domain with outward unit normal $\mathbf{n}$, let $\hbar, \mu_0, m^*, \beta > 0$, $q^* \ne 0$ (physically $q^* = 2e$ for Cooper pairs), $\alpha \in \mathbb{R}$ (with $\alpha < 0$ below $T_c$), and let $\mathbf{B}_a$ be a prescribed applied magnetic field. For a complex order parameter $\psi : \Omega \to \mathbb{C}$ and magnetic vector potential $\mathbf{A} : \Omega \to \mathbb{R}^3$ with magnetic field $\mathbf{B} = \nabla\times\mathbf{A}$, the **Ginzburg–Landau Gibbs free-energy functional** is

$$
\mathcal{G}[\psi, \mathbf{A}] = \int_\Omega \left(\alpha|\psi|^2 + \frac{\beta}{2}|\psi|^4 + \frac{1}{2m^*}\big|(-i\hbar\nabla - q^*\mathbf{A})\psi\big|^2 + \frac{|\nabla\times\mathbf{A} - \mathbf{B}_a|^2}{2\mu_0}\right)d^3 x.
$$

The functional is invariant under local $U(1)$ gauge transformations $\psi \mapsto e^{iq^*\chi/\hbar}\psi$, $\mathbf{A} \mapsto \mathbf{A} + \nabla\chi$. Its stationarity conditions are the coupled **Ginzburg–Landau equations** on $\Omega$:

$$
\alpha\psi + \beta|\psi|^2\psi + \frac{1}{2m^*}(-i\hbar\nabla - q^*\mathbf{A})^2\psi = 0,
$$

$$
\nabla\times\mathbf{B} = \mu_0\mathbf{J}_s, \qquad \mathbf{J}_s = \frac{q^*\hbar}{m^*}\operatorname{Im}(\overline{\psi}\nabla\psi) - \frac{(q^*)^2}{m^*}|\psi|^2\mathbf{A},
$$

with natural boundary conditions $\mathbf{n}\cdot(-i\hbar\nabla - q^*\mathbf{A})\psi = 0$ and $(\mathbf{B} - \mathbf{B}_a)\times\mathbf{n} = 0$ on $\partial\Omega$. For $\alpha < 0$, the uniform zero-field condensate density is $|\psi_0|^2 = -\alpha/\beta > 0$, and the **coherence length**, **penetration depth**, **thermodynamic critical field**, and **Ginzburg–Landau parameter** are

$$
\xi_{\mathrm{GL}} = \frac{\hbar}{\sqrt{2m^*|\alpha|}}, \qquad \lambda_{\mathrm{GL}} = \sqrt{\frac{m^*\beta}{\mu_0 (q^*)^2 |\alpha|}}, \qquad B_c = \sqrt{\frac{\mu_0\alpha^2}{\beta}}, \qquad \kappa_{\mathrm{GL}} = \frac{\lambda_{\mathrm{GL}}}{\xi_{\mathrm{GL}}}.
$$

## Context

Phenomenological field theory of spatially inhomogeneous superconductors near $T_c$ (derived microscopically from BCS theory by Gor'kov in 1959). At uniform $|\psi| = |\psi_0|$ with constant phase, $\mathbf{J}_s$ reduces to the London equation with penetration depth $\lambda_{\mathrm{GL}}$.

## Depends on

- [Exponential screening of a magnetic field in the London model](../../postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/superconducting-order-parameter/london-field-penetration-into-a-half-space.md)
- [Fluxoid quantization along a current-free loop](../../postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/superconducting-order-parameter/fluxoid-quantization-along-a-current-free-loop.md)

## Proof depends on

None.

## Expansion

Check gauge invariance of the covariant derivative $D_{\mathbf{A}}\psi = (-i\hbar\nabla - q^*\mathbf{A})\psi$, compute the first variation of $\mathcal{G}[\psi, \mathbf{A}]$ with respect to $\overline{\psi}$ and $\mathbf{A}$ via integration by parts to derive the Ginzburg–Landau PDEs and boundary conditions, and verify that for uniform $\psi_0$ the supercurrent reproduces London screening with $\lambda = \lambda_{\mathrm{GL}}$.

## Sources

- V. L. Ginzburg and L. D. Landau, "On the Theory of Superconductivity", *Zh. Eksp. Teor. Fiz.* 20, 1064–1082 (1950); English translation in D. ter Haar, *Collected Papers of L. D. Landau* (Pergamon, 1965), pp. 546–568.
- M. Tinkham, *Introduction to Superconductivity*, 2nd ed. (McGraw-Hill, 1996; Dover, 2004), Chapter 4, Sections 4.1–4.2.
- E. Sandier and S. Serfaty, *Vortices in the Magnetic Ginzburg–Landau Model* (Birkhäuser, 2007), Chapter 1, [doi.org](https://doi.org/10.1007/978-0-8176-4550-2).
