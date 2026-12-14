# Subag's strict off-zero-overlap second-moment gap

For critical points below an energy in the positive-complexity regime, the full second moment has rate $2\Theta_p(u)$, while pairs whose overlap is bounded away from zero have a strictly smaller exponential rate.

Let $p\ge3$, let $\operatorname{Crt}_N(u)=\operatorname{Crt}_N(({-\infty},u))$, and let $[\operatorname{Crt}_N(B,I)]_2$ be the ordered critical-point pair counter.

**Corollary (Subag, 2017, Corollary 8).** For every $u\in(-E_0(p),-E_\infty(p))$ and every $\varepsilon>0$,

$$
\begin{aligned}
\lim_{N\to\infty}\frac1N\log\mathbb E[\operatorname{Crt}_N(u)^2]
&=\lim_{N\to\infty}\frac1N\log
\mathbb E[[\operatorname{Crt}_N(({-\infty},u),(-1,1))]_2]\\
&>\limsup_{N\to\infty}\frac1N\log
\mathbb E[[\operatorname{Crt}_N(({-\infty},u),(-1,1)\setminus(-\varepsilon,\varepsilon))]_2].
\end{aligned}
$$

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](../pure-spherical-p-spin-hamiltonian.md): $\operatorname{Crt}_N(u)$
- [Two-point Kac–Rice on a fixed-overlap manifold](subag-two-point-kac-rice-on-overlap-manifold.md): $[\operatorname{Crt}_N(B,I)]_2$
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../auffinger-ben-arous-cerny-annealed-complexity.md): $E_0(p)$, $E_\infty(p)$, and $\Theta_p$
- [Subag's exponential second-moment matching](subag-exponential-second-moment-matching.md): the full second-moment rate $2\Theta_p(u)$
- [Subag's pair-complexity exponential-rate upper bound](subag-pair-complexity-rate-upper-bound.md): the off-zero pair-rate estimate
- [Equal-energy reduction for Subag's pair-complexity rate](subag-equal-energy-pair-rate-reduction.md): reduction of the rate supremum to equal energies
- [Subag's unique overlap maximizers for the pair-complexity rate](subag-off-zero-overlap-gap.md): the uniform strict gap away from $r=0$
- [Negligibility of coincident and antipodal critical-point pairs](subag-antipodal-pair-negligibility.md): equality of the full and open-overlap exponential rates

## Proof depends on

- [Subag's exponential second-moment matching](subag-exponential-second-moment-matching.md): the full rate
- [Subag's pair-complexity exponential-rate upper bound](subag-pair-complexity-rate-upper-bound.md): the off-zero upper bound
- [Equal-energy reduction for Subag's pair-complexity rate](subag-equal-energy-pair-rate-reduction.md): restriction to the diagonal energy rate
- [Subag's unique overlap maximizers for the pair-complexity rate](subag-off-zero-overlap-gap.md): strict maximality at zero overlap

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Corollary 8 and §7.
