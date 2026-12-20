# Coefficientwise bound for $L(f \otimes \chi, s) / L(f \otimes \lambda, s)$

For Dirichlet series $A(s) = \sum_{n \ge 1} a_n n^{-s}$ and $B(s) = \sum_{n \ge 1} b_n n^{-s}$ write $A \ll B$ if
$|a_n| \le b_n$ for every $n \ge 1$. Let $K$ be a quadratic field of discriminant $D$ and
$\chi(n) = \left(\frac{D}{n}\right)$ its quadratic character. For each prime $p$ let $\alpha_p, \beta_p$ be complex
numbers with $|\alpha_p| \le 1$ and $|\beta_p| \le 1$, let $\gamma$, $\eta$ be the completely multiplicative functions
on the positive integers with $\gamma(p) = \alpha_p$ and $\eta(p) = \beta_p$, and let

$$G(s) = \prod_p \frac{(1 + \alpha_p p^{1/2 - s})(1 + \beta_p p^{1/2 - s})}{(1 - \chi(p) \alpha_p p^{1/2 - s})(1 - \chi(p) \beta_p p^{1/2 - s})},$$

the product of the Dirichlet series $\sum_n |\mu(n)| \gamma(n) \sqrt n\, n^{-s}$, $\sum_n \chi(n) \gamma(n) \sqrt n\, n^{-s}$ and the
same two series for $\eta$. Then

$$G(s) \ll \left(\frac{\zeta_K(s - \tfrac12)}{\zeta(2s - 1)}\right)^2 .$$

By the [Euler product of $\zeta_K(s)/\zeta(2s)$](../../../../quadratic-forms-sums-of-squares/binary-quaternary-forms/class-number-bounds/goldfeld-oesterle-class-number-criterion-proof/dedekind-zeta-over-zeta-double-euler-product.md),
the right side is $\prod_p \bigl((1 + p^{1/2 - s}) / (1 - \chi(p) p^{1/2 - s})\bigr)^2$, the square of the series with
coefficients $\sqrt n\, \nu_D(n)$, where $\nu_D = |\mu| \star \chi$ has nonnegative values. As $\gamma(n) \sqrt n$ is completely
multiplicative, the product of $\sum_n |\mu(n)| \gamma(n) \sqrt n\, n^{-s}$ and $\sum_n \chi(n) \gamma(n) \sqrt n\, n^{-s}$ has
coefficients $\gamma(n) \sqrt n\, \nu_D(n)$, of absolute value at most $\sqrt n\, \nu_D(n)$ since $|\gamma(n)| \le 1$; the same holds
for $\eta$, and a product of dominated series is dominated by the product of the dominating series.

For a normalized newform $f$ of weight $2$ and level $N$ prime to $D$, write, for $p \nmid N$,
$1 - a_p(f) X + p X^2 = (1 - \sqrt p\, \alpha_p X)(1 - \sqrt p\, \beta_p X)$, and for $p \mid N$ put $\alpha_p = a_p(f)/\sqrt p$
and $\beta_p = 0$. By the [reality of $a_p(f)$ and its bounds](weight-two-newform-euler-product-and-sign.md),
$\alpha_p$ and $\beta_p$ are complex conjugate of absolute value $1$ for $p \nmid N$, and $|\alpha_p| \le 1$ for $p \mid N$, so
$|\alpha_p|, |\beta_p| \le 1$; by the [Euler product](../../petersson-inner-product-and-l-functions/l-functions-of-modular-forms/hecke-relations-and-euler-product-of-a-weight-two-newform.md) of $L(f, s)$, the [coefficient formula for the twist](../quadratic-twist-level.md) $f \otimes \chi$ and
of $L(f \otimes \lambda, s)$, $\lambda$ being completely multiplicative with $\lambda(p) = -1$, $G$ is
$L(f \otimes \chi, s) / L(f \otimes \lambda, s)$. This is the second half of condition (C1) of Oesterlé's form
of Goldfeld's criterion.

## Depends on

- [Kronecker symbol](../../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi$

## Proof depends on

- [Values and Euler product of $|\mu| \star \chi_D$](../../../../zeta-l-functions/dedekind-zeta-functions/abs-moebius-mul-kronecker-sym-values-has.md), for $\nu_D \ge 0$
- [Euler product of $\zeta_K(s)/\zeta(2s)$ for a quadratic field](../../../../quadratic-forms-sums-of-squares/binary-quaternary-forms/class-number-bounds/goldfeld-oesterle-class-number-criterion-proof/dedekind-zeta-over-zeta-double-euler-product.md), for the Euler product of the bounding series

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, condition (C1) of §3 and §4.1, Proposition 2, whose proof refers to the properties of newforms of §2, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
