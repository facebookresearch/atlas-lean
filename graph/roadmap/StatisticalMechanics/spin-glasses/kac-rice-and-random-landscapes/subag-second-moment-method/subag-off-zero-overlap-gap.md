# Subag's unique overlap maximizers for the pair-complexity rate

For equal low energies, Subag's pair-complexity rate has a unique overlap maximum at zero; above a larger energy magnitude its maxima move to coincident or antipodal overlap.

Let $p\ge3$, let $\Psi_p$ be the pair-complexity rate, and put

$$
u_{\mathrm{th}}(p)=\sqrt{\frac{2(p-1)}{p-2}\log(p-1)}>E_0(p).
$$

**Lemma (Subag, 2017, Lemma 7).** For fixed $u$, the function $r\mapsto\Psi_p(r,u)=\Psi_p(r,u,u)$ extends continuously to $[-1,1]$.

1. If $|u|<u_{\mathrm{th}}(p)$, its unique maximum is at $r=0$.
2. If $|u|>u_{\mathrm{th}}(p)$, its maxima are $r=1$ and $r=(-1)^{p+1}$.
3. If $|u|=u_{\mathrm{th}}(p)$, its maxima are $r=0$, $r=1$, and $r=(-1)^{p+1}$.

In particular, for $u\in(-E_0(p),-E_\infty(p))$,

$$
\Psi_p(r,u)<\Psi_p(0,u)=2\Theta_p(u)
\qquad(r\ne0).
$$

## Depends on

- [Subag's pair-complexity exponential-rate upper bound](subag-pair-complexity-rate-upper-bound.md): the function $\Psi_p$
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../auffinger-ben-arous-cerny-annealed-complexity.md): $\Theta_p$, $E_0(p)$, and $E_\infty(p)$

## Proof depends on

- [Subag's pair-complexity exponential-rate upper bound](subag-pair-complexity-rate-upper-bound.md): the explicit formula for $\Psi_p$

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Lemma 7 and §6.2.
