# Chandrasekhar mass of an ideal white dwarf

A fully degenerate, ultra-relativistic electron gas makes a white dwarf an $n = 3$ polytrope whose mass is independent of its central density, $M_{\mathrm{Ch}} = \frac{\sqrt{3\pi}}{2}\,\omega_3\,(\hbar c/G)^{3/2}(\mu_em_u)^{-2} \approx 5.83\,\mu_e^{-2}M_\odot$, about $1.46\,M_\odot$ for $\mu_e = 2$.

**Model.** Electrons form a zero-temperature ideal Fermi gas with spin degeneracy $2$, so the number density $n_e$ and the Fermi momentum $p_F$ satisfy $n_e = p_F^3/(3\pi^2\hbar^3)$. In the ultra-relativistic limit every electron has energy $pc$, and the pressure is

$$
P = \frac{(3\pi^2)^{1/3}}{4}\,\hbar c\,n_e^{4/3}.
$$

Charge neutrality ties $n_e$ to the mass density, $n_e = \rho/(\mu_em_u)$, with $\mu_e > 0$ the mean mass per electron in atomic mass units $m_u$; ions supply the mass and no pressure. The star is a static sphere of radius $R$ in Newtonian hydrostatic equilibrium on $0 < r < R$, with a regular centre ($\rho$ continuous on $[0, R)$ with $\rho(0) = \rho_c > 0$, and $P$ continuously differentiable on $[0, R)$), positive density on $[0, R)$, and zero surface pressure, $P(r) \to 0$ as $r \to R$, so that $R$ is the first zero of the density. Then $P = K\rho^{4/3}$ with

$$
K = \frac{(3\pi^2)^{1/3}\hbar c}{4(\mu_em_u)^{4/3}}.
$$

**Theorem.** For every central density $\rho_c > 0$ such a star exists and is unique: it is the [$n = 3$ polytrope](../stellar-structure/polytrope-mass-radius-relation.md) with length scale $\alpha = (K/(\pi G))^{1/2}\rho_c^{-1/3}$, radius $\alpha\xi_1$ and mass

$$
M_{\mathrm{Ch}} = 4\pi\,\omega_3\Big(\frac{K}{\pi G}\Big)^{3/2} = \frac{\sqrt{3\pi}}{2}\,\omega_3\Big(\frac{\hbar c}{G}\Big)^{3/2}\frac{1}{(\mu_em_u)^2},
$$

where $\xi_1$ is the first zero of the $n = 3$ Lane–Emden solution and $\omega_3 = -\xi_1^2\theta'(\xi_1)$. The mass is the same for all $\rho_c$, while the radius $\propto\rho_c^{-1/3}$ tends to $0$ as $\rho_c \to \infty$. The zero surface pressure is essential: the same profile cut off at $\xi_b < \xi_1$ and held by a positive surface pressure satisfies the other hypotheses with mass $4\pi\alpha^3\rho_c(-\xi_b^2\theta'(\xi_b)) < M_{\mathrm{Ch}}$.

**Numerical value.** With $\xi_1 = 6.89685$ and $\omega_3 = 2.01824$ (tabulated in the source; recomputed below), CODATA 2018 constants and $M_\odot = 1.98841 \times 10^{30}$ kg (IAU nominal $GM_\odot$ divided by $G$): $M_{\mathrm{Ch}} = 5.825\,\mu_e^{-2}M_\odot$, so $1.456\,M_\odot$ for $\mu_e = 2$ (helium, carbon, oxygen) and $1.256\,M_\odot$ for $\mu_e = 56/26$ (iron-56). The source quotes $5.836\,\mu_e^{-2}$; the two agree to 0.2%, and the comparison depends on the constants and solar-mass value each uses.

**Why this is not a universal threshold.** The value is the limit of an idealized model: it assumes complete degeneracy, the ultra-relativistic limit everywhere, no Coulomb interactions, no electron captures, Newtonian gravity, no rotation and a fixed $\mu_e$. With the full (not purely ultra-relativistic) degenerate equation of state the same model approaches this mass only as the central density tends to infinity. The effects left out do not all act in one direction: Coulomb interactions, electron captures and general relativity can lower the maximum stable mass, while rotation can raise it. The commonly quoted $1.4\,M_\odot$ is a rounded figure, not a universal threshold.

**Reproducible check.** Integrate $\theta'' + (2/\xi)\theta' + \theta^3 = 0$ with classical fourth-order Runge–Kutta from $\xi_0 = 10^{-6}$, starting on the series $\theta = 1 - \xi^2/6 + \xi^4/40$, with step $h = 10^{-3}$ and again with $h = 10^{-4}$, and locate the zero by bisection inside the last step. Both step sizes give $\xi_1 = 6.896849$ and $\omega_3 = 2.018236$, and the same code reproduces $\xi_1 = \sqrt6$ ($n = 0$) and $\pi$ ($n = 1$) to eight digits. Inserting $\omega_3$ into the closed form gives the numbers above, which agree with the tabulated value to 0.2%.

## Depends on

- [Lane–Emden solutions have a first zero below index 5](../stellar-structure/lane-emden-first-zero-below-index-five.md)
- [Mass–radius relation of polytropes](../stellar-structure/polytrope-mass-radius-relation.md)

## Proof depends on

- [Lane–Emden equation of a polytropic star](../stellar-structure/lane-emden-equation.md)
- [Lane–Emden solutions have a first zero below index 5](../stellar-structure/lane-emden-first-zero-below-index-five.md)
- [Mass–radius relation of polytropes](../stellar-structure/polytrope-mass-radius-relation.md)

## Expansion

The pressure of the zero-temperature gas is $P = \frac13\int_0^{p_F} v\,p\,\frac{8\pi p^2}{h^3}\,dp$ with $v = c$ and the factor $8\pi p^2/h^3$ counting both spin states, so $P = \frac{8\pi c}{3h^3}\int_0^{p_F}p^3\,dp = \frac{2\pi c}{3h^3}p_F^4$; with $h = 2\pi\hbar$ and $p_F = \hbar(3\pi^2n_e)^{1/3}$ this is the stated $P$. Substituting $n_e = \rho/(\mu_em_u)$ gives $K$. By the Lane–Emden equation page, the star's scaled density solves the $n = 3$ Lane–Emden problem, which has a unique solution with first zero $\xi_1$; zero surface pressure places the surface there. For $n = 3$, $\alpha^2 = 4K\rho_c^{-2/3}/(4\pi G)$, so $\alpha^3\rho_c = (K/(\pi G))^{3/2}$ and the central density cancels from $M = 4\pi\alpha^3\rho_c\omega_3$. Expanding $K^{3/2} = (3\pi^2)^{1/2}(\hbar c)^{3/2}/(8(\mu_em_u)^2)$ gives the closed form.

## Sources

- S. Chandrasekhar, *The maximum mass of ideal white dwarfs*, The Astrophysical Journal 74, 81–82 (1931), [doi:10.1086/143324](https://doi.org/10.1086/143324).
- S. Chandrasekhar, *The highly collapsed configurations of a stellar mass (second paper)*, Monthly Notices of the Royal Astronomical Society 95, 207–225 (1935), [doi:10.1093/mnras/95.3.207](https://doi.org/10.1093/mnras/95.3.207).
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Eqs. (3.36)–(3.37), (4.21)–(4.22) and Table 4.1 ($z_3 = 6.89685$, $\Theta_3 = 2.01824$).
- MIT OpenCourseWare, 8.284 *Modern Astrophysics*, Spring 2006, [readings by session](https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/), session 11 (equations of state; Lane–Emden solution applied to white dwarfs).
