# Evaporation lifetime of a Schwarzschild black hole

If a Schwarzschild black hole radiates like a black body of its horizon area at the Hawking temperature, its mass obeys $\dot M = -\alpha/M^2$ and it disappears in the finite time $M_0^3/(3\alpha)$. For photons alone this is $5120\pi G^2 M_0^3/(\hbar c^4)$.

Work in units $G = c = \hbar = k_B = 1$. Let $\sigma > 0$ be an effective Stefan–Boltzmann constant ($\sigma = \pi^2/60$ for photons alone; it scales with the number of massless degrees of freedom). The *blackbody evaporation model* is the equation

$$
\frac{dM}{dt} = -\sigma\, A(M)\, T_H(M)^4, \qquad A(M) = 16\pi M^2, \qquad T_H(M) = \frac{1}{8\pi M} ,
$$

with the [horizon area](schwarzschild-metric.md) and the [Hawking temperature](hawking-temperature-of-a-black-hole.md) $\kappa/(2\pi)$, $\kappa = 1/(4M)$, as also used on the [entropy page](bekenstein-hawking-entropy-and-the-first-law.md). It reads $\dot M = -\alpha / M^2$ with $\alpha = \sigma / (256 \pi^3)$.

1. For every $M_0 > 0$ the solution with $M(0) = M_0$ and $M > 0$ is unique, its maximal forward interval of existence is $[0, t_{ev})$, and on it

    $$
    M(t) = \big(M_0^3 - 3\alpha t\big)^{1/3}, \qquad t_{ev} = \frac{M_0^3}{3\alpha} = \frac{256\pi^3}{3\sigma} M_0^3 .
    $$

2. As $t \uparrow t_{ev}$, $M(t) \to 0$ and $T_H(M(t)) \to \infty$; the luminosity $\alpha / M(t)^2$ is unbounded.
3. For $\sigma = \pi^2/60$, $t_{ev} = 5120\pi M_0^3$, which in SI units is $t_{ev} = 5120\pi G^2 M_0^3 / (\hbar c^4)$.
4. The time to lose half the mass is $\tfrac78 t_{ev}$.

The model omits greybody factors and the dependence of the emitted species on the temperature; with them the law $t_{ev} \propto M_0^3$ survives while the hole is too cold to emit massive particles, but the constant changes, as computed by Page. Part 3 is therefore a statement about the model, not a prediction of the lifetime of a physical black hole.

## Depends on

- [Schwarzschild metric](schwarzschild-metric.md): the horizon area
- [Hawking temperature of a Schwarzschild black hole](hawking-temperature-of-a-black-hole.md): the temperature $T_H(M) = 1/(8\pi M)$ used in the emission law

## Proof depends on

None.

## Expansion

The equation separates: $d(M^3)/dt = -3\alpha$, so $M^3$ decreases linearly, and uniqueness holds because $M \mapsto -\alpha/M^2$ is locally Lipschitz on $(0, \infty)$. The constants: $16\pi / (8\pi)^4 = 1/(256\pi^3)$, and with $\sigma = \pi^2/60$, $\alpha = 1/(15360\pi)$, so $t_{ev} = 5120\pi M_0^3$. Part 4: $M^3 = M_0^3/8$ is reached at $t = \tfrac{7}{8}\, M_0^3 / (3\alpha)$. A refined page would replace $\sigma A T^4$ by the sum over species of greybody-weighted Planck spectra.

## Sources

- S. W. Hawking, "Particle creation by black holes", *Communications in Mathematical Physics* 43 (1975), 199–220. [doi:10.1007/BF02345020](https://doi.org/10.1007/BF02345020)
- D. N. Page, "Hawking radiation and black hole thermodynamics", New Journal of Physics 7 (2005), 203; [arXiv:hep-th/0409024v3](https://arxiv.org/abs/hep-th/0409024v3), §2, Eq. (19): the greybody-corrected Schwarzschild emission rate, still proportional to $M^{-2}$, with species-dependent coefficients. https://doi.org/10.1088/1367-2630/7/1/203
- K. Kassner, "Radially falling test particle approaching an evaporating black hole", Canadian Journal of Physics 97 (2019), 267–276; [arXiv:1801.00272v2](https://arxiv.org/abs/1801.00272v2), Eqs. (27)–(30): the photon-only blackbody model, $dM/dt = -\hbar c^4/(15360\pi G^2M^2)$ and the lifetime $5120\pi G^2M_0^3/(\hbar c^4)$. https://doi.org/10.1139/cjp-2017-1001
- D. N. Page, "Particle emission rates from a black hole: Massless particles from an uncharged, nonrotating hole", *Physical Review D* 13 (1976), 198–206. [doi:10.1103/PhysRevD.13.198](https://doi.org/10.1103/PhysRevD.13.198)
- L. Susskind, The Theoretical Minimum, Cosmology and Black Holes (Winter 2011), lectures on black hole entropy and radiation. [lecture page](https://theoreticalminimum.com/courses/topics-string-theory/2011/winter/lecture-7)
