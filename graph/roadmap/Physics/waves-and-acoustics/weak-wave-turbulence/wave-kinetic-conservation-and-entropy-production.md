# Conservation laws and H-theorem for kinetic wave equations

Positive decaying classical solutions of the three-wave kinetic equation conserve total energy and momentum, while four-wave kinetic solutions additionally conserve total wave action; both obey non-negative formal entropy production whose integrands vanish pointwise on Rayleigh–Jeans distributions.

**Theorem.** Let $n : (\mathbb{R}^d \setminus \{0\}) \times [0, T) \to (0, \infty)$ be a strictly positive classical solution of either the three-wave or four-wave kinetic equation (for a regular resonant surface measure) whose collision integral and weighted moments $\int \phi(k) \mathrm{St}[n]\,(k) \, dk$ converge absolutely for $\phi \in \{1, \omega(k), k_j, n_k^{-1}\}$ so that Fubini's theorem and index permutation on the resonant manifold are justified. Assume that $N[n]$, $E[n]$, and $P[n]$ are finite for each $t$ and differentiable in $t$, with derivatives $\int \partial_t n_k \, dk$, $\int \omega_k \partial_t n_k \, dk$, and $\int k \, \partial_t n_k \, dk$; $\frac{dS}{dt}$ denotes the entropy production $\int n_k^{-1} \partial_t n_k \, dk$, the formal time derivative of the wave entropy $S[n] = \int \ln n_k \, dk$.

1. **Three-wave conservation and entropy production:** For $\partial_t n_k = \mathrm{St}_3[n]\,(k)$, the total energy $E[n] = \int \omega_k n_k \, dk$ and total momentum $P[n] = \int k n_k \, dk$ are invariant in time, while the entropy production satisfies

    $$
    \frac{dS}{dt} = 4\pi \int |V^k_{12}|^2 \, \delta(k - k_1 - k_2) \, \delta(\omega_k - \omega_1 - \omega_2) \, n_k n_1 n_2 \left( \frac{1}{n_k} - \frac{1}{n_1} - \frac{1}{n_2} \right)^2 dk \, dk_1 \, dk_2 \ge 0.
    $$

2. **Four-wave conservation and entropy production:** For $\partial_t n_k = \mathrm{St}_4[n]\,(k)$, total wave action $N[n] = \int n_k \, dk$, total energy $E[n]$, and total momentum $P[n]$ are all invariant in time, and the entropy production satisfies

    $$
    \frac{dS}{dt} = \pi \int |T^{k k_1}_{k_2 k_3}|^2 \, \delta(k + k_1 - k_2 - k_3) \, \delta(\omega_k + \omega_1 - \omega_2 - \omega_3) \, n_k n_1 n_2 n_3 \left( \frac{1}{n_k} + \frac{1}{n_1} - \frac{1}{n_2} - \frac{1}{n_3} \right)^2 dk \, dk_1 \, dk_2 \, dk_3 \ge 0.
    $$

3. **Pointwise Rayleigh–Jeans cancellation (outside the finite-moment class):** Separately from the finite-moment hypotheses above (for any global Rayleigh–Jeans distribution, $\int_{\mathbb{R}^d} n_k (\omega_k + \mu + v \cdot k) \, dk = \int_{\mathbb{R}^d} T \, dk = +\infty$, so $N$, $E$, and $P$ cannot all be finite simultaneously, placing it outside the finite-moment class above), the three-wave collision and entropy-production integrands vanish pointwise on every resonant triad $(k_1, k_2, k) \in \mathcal{R}_3(\omega)$ for $n_k = T / (\omega_k + v \cdot k)$ (with $T > 0$ and $\omega_k + v \cdot k > 0$), and the four-wave collision and entropy-production integrands vanish pointwise on every resonant quartet $(k, k_1, k_2, k_3) \in \mathcal{R}_4(\omega)$ for $n_k = T / (\omega_k + \mu + v \cdot k)$ (with $T > 0$ and $\omega_k + \mu + v \cdot k > 0$).

## Depends on

- [Three-wave kinetic equation](three-wave-kinetic-equation.md)
- [Hasselmann–Zakharov four-wave kinetic equation](four-wave-kinetic-equation-hasselmann-zakharov.md)

## Proof depends on

- [Three-wave kinetic equation](three-wave-kinetic-equation.md)
- [Hasselmann–Zakharov four-wave kinetic equation](four-wave-kinetic-equation-hasselmann-zakharov.md)

## Sources

- V. E. Zakharov, V. S. L'vov, and G. Falkovich, *Kolmogorov Spectra of Turbulence I: Wave Turbulence*, Springer-Verlag (1992), Section 2.2, pp. 71–76, [DOI:10.1007/978-3-642-50052-7](https://doi.org/10.1007/978-3-642-50052-7).
- S. Nazarenko, *Wave Turbulence*, Lecture Notes in Physics 825, Springer-Verlag (2011), Chapter 8 (Conserved Quantities in Wave Turbulence and their Cascades), pp. 119–132, [DOI:10.1007/978-3-642-15942-8](https://doi.org/10.1007/978-3-642-15942-8).
