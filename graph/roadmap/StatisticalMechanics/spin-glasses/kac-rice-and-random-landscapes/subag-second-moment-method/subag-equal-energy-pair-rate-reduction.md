# Equal-energy reduction for Subag's pair-complexity rate

In the low-energy regime, the energy supremum in Subag's pair-complexity rate is attained on the diagonal $u_1=u_2$. A related diagonal reduction controls the complete open-overlap pair count whenever the energy window reaches the positive-complexity regime.

Let $p\ge3$ and call a subset of $\mathbb R$ *nice* if it is a finite union of non-degenerate open intervals.

**Lemma (Subag, 2017, Lemma 6).**

1. If $B\subset(-\infty,-E_\infty(p))$ is nice, then for every $r\in(-1,1)$,

    $$
    \sup_{u_1,u_2\in B}\Psi_p(r,u_1,u_2)
    =\sup_{u\in B}\Psi_p(r,u).
    $$

2. If a nice set $B$ intersects $(-E_0(p),E_0(p))$, then

    $$
    \limsup_{N\to\infty}\frac1N\log
    \mathbb E[[\operatorname{Crt}_N(B,(-1,1))]_2]
    \le\sup_{r\in(-1,1)}\sup_{u\in B}\Psi_p(r,u).
    $$

## Depends on

- [Subag's pair-complexity exponential-rate upper bound](subag-pair-complexity-rate-upper-bound.md): the function $\Psi_p$ and the pair-count rate estimate
- [Negligibility of coincident and antipodal critical-point pairs](subag-antipodal-pair-negligibility.md): comparison of open-overlap pairs with the full square
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../auffinger-ben-arous-cerny-annealed-complexity.md): $E_0(p)$ and $E_\infty(p)$

## Proof depends on

- [Negligibility of coincident and antipodal critical-point pairs](subag-antipodal-pair-negligibility.md): the two endpoint-pair comparisons in the proof of the second part
- [Subag's pair-complexity exponential-rate upper bound](subag-pair-complexity-rate-upper-bound.md): the variational upper bound

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Lemma 6 and §6.1.
