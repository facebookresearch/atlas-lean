# Golse–Saint-Raymond incompressible Navier–Stokes hydrodynamic limit

Under diffusive Navier–Stokes scaling around a global Maxwellian $M$, macroscopic fluctuations of DiPerna–Lions renormalized Boltzmann solutions converge weakly to Leray weak solutions of the incompressible Navier–Stokes–Fourier equations.

Let $M(v) = (2\pi)^{-3/2} e^{-|v|^2/2}$ be the global Maxwellian on $\mathbb{R}^3$, and consider the scaled Boltzmann equation in the diffusive incompressible regime (Knudsen number $\mathrm{Kn} = \varepsilon$ and Mach number $\mathrm{Ma} = \varepsilon$ simultaneously, with time rescaled by $\varepsilon^{-1}$):

$$
\varepsilon\, \partial_t f_\varepsilon + v \cdot \nabla_x f_\varepsilon = \frac{1}{\varepsilon}\, Q(f_\varepsilon, f_\varepsilon)
\qquad \text{on } (0, \infty) \times \mathbb{R}^3 \times \mathbb{R}^3,
$$

for a bounded angular-cutoff collision kernel $B$ (and extended to hard-sphere and general hard cutoff potentials in Golse–Saint-Raymond, 2009). Write fluctuations around equilibrium as $f_\varepsilon = M(1 + \varepsilon g_\varepsilon)$, with initial data $f_\varepsilon(0) = M(1 + \varepsilon g_\varepsilon^{\mathrm{in}})$ of bounded relative entropy $\varepsilon^{-2} H(f_\varepsilon(0) \mid M) \le C_0$, and let

$$
u^{\mathrm{in}} = \lim_{\varepsilon \downarrow 0} \mathbb{P}\Big(\int_{\mathbb{R}^3} v\, g_\varepsilon^{\mathrm{in}}\, M\, dv\Big),
\qquad
\theta^{\mathrm{in}} = \lim_{\varepsilon \downarrow 0} \int_{\mathbb{R}^3} \Big(\frac{|v|^2}{5} - 1\Big) g_\varepsilon^{\mathrm{in}}\, M\, dv,
$$

where $\mathbb{P}$ is the Leray projection onto divergence-free vector fields (limits in the sense of distributions, along a subsequence). The initial data are *well prepared* if $g_\varepsilon^{\mathrm{in}}$ converges entropically, in the sense of Golse–Saint-Raymond (2004), to $u^{\mathrm{in}} \cdot v + \theta^{\mathrm{in}} (|v|^2 - 5)/2$.

**Theorem (Golse–Saint-Raymond, 2004, Theorem 1.6 and Corollary 1.8; 2009).** Along a subsequence as $\varepsilon \downarrow 0$, the macroscopic velocity and temperature fluctuations $\int_{\mathbb{R}^3} v\, g_\varepsilon M\, dv$ and $\int_{\mathbb{R}^3} \big(\frac{|v|^2}{3} - 1\big) g_\varepsilon M\, dv$ of DiPerna–Lions renormalized solutions $f_\varepsilon$ converge weakly in $L^1_{\mathrm{loc}}$ to $(u, \theta)$, a weak solution with initial data $(u^{\mathrm{in}}, \theta^{\mathrm{in}})$ of the *incompressible Navier–Stokes–Fourier system*

$$
\nabla_x \cdot u = 0,
\qquad
\partial_t u + u \cdot \nabla_x u + \nabla_x p = \nu\, \Delta_x u,
\qquad
\partial_t \theta + u \cdot \nabla_x \theta = \kappa_{\mathrm{diff}}\, \Delta_x \theta,
$$

and for well-prepared initial data $(u, \theta)$ is a Leray solution. Here the kinematic viscosity $\nu = \mu(1) > 0$ and thermal diffusivity $\kappa_{\mathrm{diff}} = \frac{2}{5} \kappa(1) > 0$ are determined directly by the unit-temperature Chapman–Enskog transport coefficients $\mu(1)$ and $\kappa(1)$ via $L^{-1}$.

## Depends on

- [First-order Chapman–Enskog Navier–Stokes closure and transport coefficients](../boltzmann-theory-and-chapman-enskog/chapman-enskog-navier-stokes-transport-coefficients.md): Chapman–Enskog Navier–Stokes transport coefficients $\mu$ and $\kappa$
- [DiPerna–Lions global existence of renormalized Boltzmann solutions](diperna-lions-renormalized-boltzmann-solutions.md): global renormalized solutions with mass conservation, kinetic-energy control, and absolute-entropy and entropy-production bounds

## Proof depends on

- [First-order Chapman–Enskog Navier–Stokes closure and transport coefficients](../boltzmann-theory-and-chapman-enskog/chapman-enskog-navier-stokes-transport-coefficients.md): identification of the limiting viscous stress and heat flux via $L^{-1} B$ and $L^{-1} A$
- [DiPerna–Lions global existence of renormalized Boltzmann solutions](diperna-lions-renormalized-boltzmann-solutions.md): existence, mass conservation, kinetic-energy control, and absolute-entropy and entropy-production bounds; the relative-entropy inequality the limit also uses is not stated on that page

## Expansion

Expand into: (1) Bardos–Golse–Levermore formal program and uniform $O(\varepsilon^2)$ relative-entropy and $O(\varepsilon^2)$ entropy-dissipation a priori estimates; (2) splitting fluctuations into bounded and large-deviation parts controlling the renormalized truncation error; (3) sharp $L^1$ velocity-averaging compactness for the acoustic-free Leray projection $\mathbb{P}(u_\varepsilon)$; (4) cancellation of fast acoustic waves (Lions–Masmoudi / compensated compactness) to pass to the limit in the quadratic convection term $u_\varepsilon \otimes u_\varepsilon$.

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, Theorem 1.6 and Corollary 1.8, [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
- F. Golse and L. Saint-Raymond, "The incompressible Navier–Stokes limit of the Boltzmann equation for hard cutoff potentials", *Journal de Mathématiques Pures et Appliquées* 91 (2009), 508–552, [doi:10.1016/j.matpur.2009.01.013](https://doi.org/10.1016/j.matpur.2009.01.013).
- C. Bardos, F. Golse, and C. D. Levermore, "Fluid dynamic limits of kinetic equations II: Convergence proofs for the Boltzmann equation", *Communications on Pure and Applied Mathematics* 46 (1993), 667–753, [doi:10.1002/cpa.3160460503](https://doi.org/10.1002/cpa.3160460503).
- L. Saint-Raymond, *Hydrodynamic Limits of the Boltzmann Equation*, Lecture Notes in Mathematics 1971, Springer, 2009, Chapter 4, Theorem 4.1.1, [doi:10.1007/978-3-540-92847-8](https://doi.org/10.1007/978-3-540-92847-8).
