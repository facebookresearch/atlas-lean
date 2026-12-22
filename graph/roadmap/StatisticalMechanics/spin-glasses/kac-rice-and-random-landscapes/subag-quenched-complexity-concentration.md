# Subag's sharp second-moment matching for spherical p-spin critical points

For pure spherical $p$-spin glasses, the second moment of the number of all critical points below an energy in the positive-complexity regime is asymptotic to the square of its first moment.

Let $p\ge3$, let $-E_0(p)<-E_\infty(p)$ be the ground-state and threshold energy densities, and let $\operatorname{Crt}_N(u)=\operatorname{Crt}_N(({-\infty},u))$ count all critical points of $H_{N,p}$ below intensive energy $u$.

**Theorem (Subag, 2017, Theorem 1).** For every $u\in(-E_0(p),-E_\infty(p))$,

$$
\lim_{N\to\infty}
\frac{\mathbb E[\operatorname{Crt}_N(u)^2]}
{(\mathbb E[\operatorname{Crt}_N(u)])^2}=1.
$$

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](pure-spherical-p-spin-hamiltonian.md): the counter $\operatorname{Crt}_N(u)$
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](auffinger-ben-arous-cerny-annealed-complexity.md): the interval $(-E_0(p),-E_\infty(p))$

## Proof depends on

- [Subag's local first-moment asymptotic](subag-second-moment-method/subag-local-first-moment-asymptotic.md): the sharp first-moment comparison in shrinking energy windows
- [Subag's near-orthogonal second-moment upper bound](subag-second-moment-method/subag-near-orthogonal-second-moment.md): the matching near-zero-overlap upper bound
- [Subag's top-energy near-orthogonal exhaustion](subag-second-moment-method/subag-top-energy-near-orthogonal-exhaustion.md): reduction of the full second moment to those windows

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Theorem 1 and §8.
