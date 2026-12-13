# Coefficientwise bound for $L(f \otimes \chi, s) / L(f \otimes \lambda, s)$

For Dirichlet series $A(s) = \sum_{n \ge 1} a_n n^{-s}$ and $B(s) = \sum_{n \ge 1} b_n n^{-s}$ write $A \ll B$ if
$|a_n| \le b_n$ for every $n \ge 1$. Let $D$ be a [fundamental discriminant](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/is-fundamental-discriminant.md) and
$\chi(n) = \left(\frac{D}{n}\right)$ the [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), and let $\gamma$, $\eta$ be completely multiplicative functions on the positive integers with $|\gamma(p)| \le 1$ and $|\eta(p)| \le 1$ at every prime $p$. Let $G(s)$ be the product of the Dirichlet series $\sum_n |\mu(n)| \gamma(n) \sqrt n\, n^{-s}$ and $\sum_n \chi(n) \gamma(n) \sqrt n\, n^{-s}$ and the
same two series for $\eta$, formally the Euler product

$$G(s) = \prod_p \frac{(1 + \gamma(p) p^{1/2 - s})(1 + \eta(p) p^{1/2 - s})}{(1 - \chi(p) \gamma(p) p^{1/2 - s})(1 - \chi(p) \eta(p) p^{1/2 - s})}.$$

Let $\nu_D = |\mu| \star \chi$ be the Dirichlet convolution of the absolute value of the Möbius function with $\chi$. Then

$$G(s) \ll \Bigl(\sum_{n \ge 1} \sqrt n\, \nu_D(n)\, n^{-s}\Bigr)^2 .$$

## Related topics

- [Values and Euler product of $|\mu| \star \chi_D$](../../../zeta-l-functions/dedekind-zeta-functions/abs-moebius-mul-kronecker-sym-values-has.md): for a fundamental discriminant $D$, $\nu_D$ is multiplicative with $\nu_D(p^k) = \chi_D(p)^{k-1}(1 + \chi_D(p))$, so its values are nonnegative, and its Dirichlet series has the corresponding Euler product.
- [Euler product of $\zeta_K(s)/\zeta(2s)$ for a quadratic field](../../../quadratic-forms-sums-of-squares/binary-quaternary-forms/goldfeld-oesterle-class-number-criterion-proof/dedekind-zeta-over-zeta-double-euler-product.md): for a quadratic field $K$ of discriminant $D$ and $\operatorname{Re} s > 1$, $\zeta_K(s)/\zeta(2s) = \prod_p (1 + p^{-s})/(1 - \chi(p) p^{-s})$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, condition (C1) of §3 and §4.1, Proposition 2, whose proof refers to the properties of newforms of §2, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
- Oesterlé bounds $G(s)$, for $G = L(f \otimes \chi, s)/L(f \otimes \lambda, s)$ and a newform $f$, by $(\zeta_K(s - \tfrac12)/\zeta(2s - 1))^2$ for an imaginary quadratic field $K$; the statement above, with the square of $\sum_n \sqrt n\, \nu_D(n) n^{-s}$ on the right and any completely multiplicative $\gamma$, $\eta$ bounded by $1$ at the primes, is derived here.
