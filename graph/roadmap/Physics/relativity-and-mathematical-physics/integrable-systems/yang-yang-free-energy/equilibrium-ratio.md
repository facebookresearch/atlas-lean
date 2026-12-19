# Equilibrium ratio of holes to particles

Let $c,T>0$ and $\mu\in\mathbb R$. Let $\varepsilon$ be the real Yang–Yang solution with $\varepsilon(k)-k^2$ bounded. For every nonnegative pair of particle and hole densities satisfying the Bethe constraint with finite particle, energy and entropy densities, in units $\hbar=2m=k_{\mathrm B}=1$ one has

$$
\mathcal G(\rho,\rho_h)\ge-\frac{T}{2\pi}\int_{\mathbb R}\log(1+e^{-\varepsilon(k)/T})\,dk.
$$

Equality holds if and only if

$$
\rho_h(k)=e^{\varepsilon(k)/T}\rho(k)
$$

for almost every $k\in\mathbb R$. Neither density is assumed strictly positive.

## Depends on

- [Particle and hole density constraint](particle-and-hole-densities.md)
- [Grand potential functional of the Bethe densities](free-energy-functional.md)
- [Real dressed energy of the repulsive gas](../yang-yang-iteration/real-dressed-energy.md)

## Proof depends on

None.

## Expansion

Compare the particle fraction with $1/(1+e^{\varepsilon/T})$ by the binary entropy inequality. Include fractions zero and one using $0\log 0=0$, and establish the exact equality condition. Use the density constraint and the dressed energy equation to cancel the two kernel integrals, justifying their interchange. Deduce the almost-everywhere equality criterion from the nonnegative entropy gap and strict positivity of the total density.

## Sources

- M. Takahashi, [*Thermodynamical Bethe Ansatz and Condensed Matter*](https://arxiv.org/pdf/cond-mat/9708087v1), lecture notes, arXiv:cond-mat/9708087v1 (1997), part 2, §3, (13)–(17) and (20)–(23), for the ratio and equilibrium value, not a first variation at zero density.
- Z. Ristivojevic, [*The Lieb–Liniger model*](https://arxiv.org/pdf/2604.24784v1), J. Phys. A 59 (2026), 373001, arXiv:2604.24784v1, §8.1, (8.2)–(8.4).
