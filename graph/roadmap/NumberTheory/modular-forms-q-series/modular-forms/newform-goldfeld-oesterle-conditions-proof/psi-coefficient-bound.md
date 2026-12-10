# Coefficientwise bound for $L(f, s) L(f \otimes \lambda, s)$

For Dirichlet series $A(s) = \sum_{n \ge 1} a_n n^{-s}$ and $B(s) = \sum_{n \ge 1} b_n n^{-s}$ write $A \ll B$ if
$|a_n| \le b_n$ for every $n \ge 1$. For each prime $p$ let $\alpha_p, \beta_p$ be complex numbers forming a
[Satake pair](../ramanujan-petersson-conjecture/is-satake-pair.md) with local exponent $0$ at $p$, that is
$|\alpha_p \beta_p| = 1$ and $|\alpha_p| = |\beta_p| = 1$, and let $c$, $c'$ be the completely multiplicative functions on
the positive integers with $c(p) = \alpha_p^2$ and $c'(p) = \beta_p^2$. Let

$$\Psi(s) = \Bigl(\sum_{m \ge 1} c(m)\, m \cdot m^{-2s}\Bigr) \Bigl(\sum_{m \ge 1} c'(m)\, m \cdot m^{-2s}\Bigr)
= \prod_p \frac{1}{(1 - \alpha_p^2 p^{1 - 2s})(1 - \beta_p^2 p^{1 - 2s})}.$$

Then

$$\Psi(s) \ll \zeta(2s - 1)^2 = \Bigl(\sum_{m \ge 1} m \cdot m^{-2s}\Bigr)^2 .$$

Indeed $|c(m)| = |c'(m)| = 1$, so each factor of $\Psi$ is dominated by $\zeta(2s - 1)$, and a product of dominated series
is dominated by the product of the dominating series, which have nonnegative coefficients.

For a normalized newform $f = \sum a_n q^n$ of weight $2$ and level $N$ and a prime $p \nmid N$, write
$1 - a_p X + p X^2 = (1 - \sqrt p\, \alpha_p X)(1 - \sqrt p\, \beta_p X)$; by the
[reality of $a_p$ and the bound $|a_p| \le 2\sqrt p$](weight-two-newform-euler-product-and-sign.md), $\alpha_p$
and $\beta_p$ are complex conjugate of absolute value $1$, so $(\alpha_p, \beta_p)$ is
such a pair, and, by the [Euler product](../l-functions-of-modular-forms/hecke-relations-and-euler-product-of-a-weight-two-newform.md) of $L(f, s)$, the factor at $p$ of $L(f, s) L(f \otimes \lambda, s)$, where $\lambda$ is the completely
multiplicative function with $\lambda(p) = -1$, is the factor at $p$ of $\Psi$. At a prime $p \mid N$ the factor of
$L(f, s) L(f \otimes \lambda, s)$ is $(1 - a_p^2 p^{-2s})^{-1}$ with $a_p \in \{0, 1, -1\}$, whose coefficients are
also bounded by those of the factor $(1 - p^{1 - 2s})^{-2}$ of $\zeta(2s - 1)^2$. This is the first half of
condition (C1) of Oesterlé's form of Goldfeld's criterion for $\Psi(s) = L(f, s) L(f \otimes \lambda, s)$.

## Depends on

- [Satake pairs with a given local exponent](../ramanujan-petersson-conjecture/is-satake-pair.md), for the hypothesis on $\alpha_p, \beta_p$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, condition (C1) of §3 and §4.1, Proposition 2, whose proof refers to the properties of newforms of §2, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
