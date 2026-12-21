# $\zeta_K(s)$ and $\zeta_K(s)/\zeta(2s)$ as sums over reduced forms

Let $K$ be an imaginary quadratic field of discriminant $-d$ with $d > 4$, let $\zeta_K$ be its
Dedekind zeta function, and let $Q_d^{\mathrm{réd}}$ be the set of
[Gauss-reduced](../../binary-quadratic-forms/is-gauss-reduced.md) forms
$q(x, y) = ax^2 + bxy + cy^2$ with integer coefficients and $b^2 - 4ac = -d$; write $a(q)$ for the first
coefficient $a$ of $q$. Then, for $\operatorname{Re} s > 1$, Oesterlé's (1.3.1)

$$\zeta_K(s) = \sum_{q \in Q_d^{\mathrm{réd}}} \Bigl(a(q)^{-s} \zeta(2s) + \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}} q(m, n)^{-s}\Bigr)$$

and (1.3.2)

$$\frac{\zeta_K(s)}{\zeta(2s)} = \sum_{q \in Q_d^{\mathrm{réd}}} \Bigl(a(q)^{-s} + \sum_{k \ge 1} r^*_q(k)\, k^{-s}\Bigr)$$

hold, all series converging absolutely, where $r^*_q(k)$ is the number of $(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}$ with
$\gcd(m, n) = 1$ and $q(m, n) = k$.

*Remark.* $\sum_{k \ge 1} r^*_q(k) k^{-s}$ is the lattice sum $\sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1},\ \gcd(m, n) = 1} q(m, n)^{-s}$ of
Oesterlé's (1.3.2), regrouped by the value $k = q(m, n)$, which is legitimate as the lattice sum converges absolutely.

The argument (by counting representations rather than through ideal classes). Write $D = -d$. The coefficients
$b_n$ of the right side of (1.3.2) are $\nu_D(n)$, where $\nu_D = |\mu| \star \chi_D$
([the coefficients of the reduced-forms series](zeta-over-zeta-double-reduced-forms-proof/reduced-forms-series-coefficients.md)), and
$\sum_n \nu_D(n) n^{-s} = \prod_p (1 + p^{-s})/(1 - \chi_D(p) p^{-s}) = \zeta_K(s)/\zeta(2s)$
([values and Euler product of $|\mu| \star \chi_D$](../../../../zeta-l-functions/dedekind-zeta-functions/abs-moebius-mul-kronecker-sym-values-has.md),
[the Euler product of $\zeta_K(s)/\zeta(2s)$](dedekind-zeta-over-zeta-double-euler-product.md)); this is (1.3.2). Multiplying by $\zeta(2s)$ and
using items 2 and 3 of [the lattice sums by the second coordinate](../../../../modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/positive-definite-form-lattice-sums.md) for each $q$, then item 1, gives (1.3.1).

## Depends on

- [Gauss-reduced binary quadratic forms](../../binary-quadratic-forms/is-gauss-reduced.md), for $Q_d^{\mathrm{réd}}$
- [Dedekind zeta function of a quadratic field as $\zeta(s) L(s, \chi_D)$](../../../../zeta-l-functions/dirichlet-l-functions/dedekind-zeta-quadratic-field-factorization.md), for $\zeta_K$

## Proof depends on

- [The coefficients of the reduced-forms series](zeta-over-zeta-double-reduced-forms-proof/reduced-forms-series-coefficients.md), for $b_n = \nu_D(n)$
- [Values and Euler product of $|\mu| \star \chi_D$](../../../../zeta-l-functions/dedekind-zeta-functions/abs-moebius-mul-kronecker-sym-values-has.md), for the Euler product of $\sum \nu_D(n) n^{-s}$
- [Euler product of $\zeta_K(s)/\zeta(2s)$ for a quadratic field](dedekind-zeta-over-zeta-double-euler-product.md), for its value $\zeta_K(s)/\zeta(2s)$
- [Lattice sums of a positive definite binary form, by the second coordinate](../../../../modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/positive-definite-form-lattice-sums.md), for the regrouping into (1.3.1)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.2 (p. 311) and §1.3 with (1.3.1) and (1.3.2) (p. 312), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
