# Chandrasekhar mass of an ideal white dwarf

A fully degenerate, ultra-relativistic electron gas makes a white dwarf an $n = 3$ polytrope whose mass is independent of its central density.

**Model.** Electrons form a zero-temperature ideal Fermi gas with spin degeneracy $2$; in the ultra-relativistic limit the pressure is $P = K\rho^{4/3}$ with the [electron pressure coefficient](../ideal-white-dwarf-mass-scaling/electron-pressure-coeff.md)

$$K = \frac{(3\pi^2)^{1/3}\,\hbar c}{4\,(\mu_e m_u)^{4/3}},$$

where $\mu_e m_u$ is the mass per electron. A [free-surface equilibrium](free-surface-model.md) of radius $R$ is a static sphere in Newtonian hydrostatic equilibrium with this equation of state, a regular centre, positive density on $[0, R)$, pressure continuously differentiable there, and $P(r) \to 0$ as $r \to R$.

**Theorem.** Let $\hbar c$, $\mu_e m_u$ and $G$ be positive. There are a regular index-three Lane–Emden profile $\theta$, its first zero $z > 0$ and its one-sided surface flux $\omega = -z^2\theta'(z^-) > 0$, universal, such that for every central density $\rho_c > 0$ there is a free-surface equilibrium with $\rho(0) = \rho_c$, and it is unique: its radius is $R = \alpha z$ for the [length scale](../ideal-white-dwarf-mass-scaling/length-scale.md) $\alpha = \sqrt{K/(\pi G)}\;\rho_c^{-1/3}$, its density is $\rho(r) = \rho_c\,\theta(r/\alpha)^3$ on $[0, R)$, any other free-surface equilibrium of the same central density has the same radius, density and pressure there and the same mass, and its [mass](../ideal-white-dwarf-mass-scaling/mass.md) is

$$M = \frac{\sqrt{3\pi}}{2}\,\omega\,\Bigl(\frac{\hbar c}{G}\Bigr)^{3/2}\frac{1}{(\mu_e m_u)^2},$$

independent of $\rho_c$, while the radius is proportional to $\rho_c^{-1/3}$.

## Sources

- S. Chandrasekhar, *The maximum mass of ideal white dwarfs*, The Astrophysical Journal 74, 81–82 (1931), [doi:10.1086/143324](https://doi.org/10.1086/143324).
- S. Chandrasekhar, *The highly collapsed configurations of a stellar mass (second paper)*, Monthly Notices of the Royal Astronomical Society 95, 207–225 (1935), [doi:10.1093/mnras/95.3.207](https://doi.org/10.1093/mnras/95.3.207).
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Eqs. (3.36)–(3.37), (4.21)–(4.22) and Table 4.1 ($z_3 = 6.89685$, $\Theta_3 = 2.01824$).
- MIT OpenCourseWare, 8.284 *Modern Astrophysics*, Spring 2006, [readings by session](https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/), session 11 (equations of state; Lane–Emden solution applied to white dwarfs).
