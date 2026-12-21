# Subag's exponential second-moment matching

Whenever the expected number of critical points below an energy does not vanish exponentially, its second moment and the square of its first moment have the same exponential rate.

Let $p\ge3$ and let $\operatorname{Crt}_N(u)=\operatorname{Crt}_N(({-\infty},u))$.

**Theorem (Subag, 2017, Theorem 3).** For every $u\in(-E_0(p),\infty)$,

$$
\lim_{N\to\infty}\frac1N\log\mathbb E[\operatorname{Crt}_N(u)^2]
=2\lim_{N\to\infty}\frac1N\log\mathbb E[\operatorname{Crt}_N(u)]
=2\Theta_p(u).
$$

## Depends on

- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../auffinger-ben-arous-cerny-annealed-complexity.md): the first-moment rate $\Theta_p(u)$ and its zero $-E_0(p)$
- [Subag's pair-complexity exponential-rate upper bound](subag-pair-complexity-rate-upper-bound.md): the variational upper bound for pair counts
- [Equal-energy reduction for Subag's pair-complexity rate](subag-equal-energy-pair-rate-reduction.md): the energy-diagonal reduction
- [Subag's unique overlap maximizers for the pair-complexity rate](subag-off-zero-overlap-gap.md): the maximizing overlaps
- [Negligibility of coincident and antipodal critical-point pairs](subag-antipodal-pair-negligibility.md): replacement of the closed overlap interval by $(-1,1)$

## Proof depends on

- [Subag's pair-complexity exponential-rate upper bound](subag-pair-complexity-rate-upper-bound.md): the pair-count upper bound
- [Equal-energy reduction for Subag's pair-complexity rate](subag-equal-energy-pair-rate-reduction.md): reduction of the energy supremum
- [Subag's unique overlap maximizers for the pair-complexity rate](subag-off-zero-overlap-gap.md): evaluation of the overlap supremum
- [Negligibility of coincident and antipodal critical-point pairs](subag-antipodal-pair-negligibility.md): endpoint-pair removal

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Theorem 3 and §7.
