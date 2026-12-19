# Coefficient bound $\Psi(s) \ll \zeta(2s - 1)^2$ for Satake pairs of local exponent $0$

For Dirichlet series $A(s) = \sum_{n \ge 1} a_n n^{-s}$ and $B(s) = \sum_{n \ge 1} b_n n^{-s}$ write $A \ll B$ if
$|a_n| \le b_n$ for every $n \ge 1$. For each prime $p$ let $\alpha_p, \beta_p$ be complex numbers forming a
[Satake pair](../../petersson-inner-product-and-l-functions/ramanujan-petersson-conjecture/is-satake-pair.md) with local exponent $0$ at $p$, that is
$|\alpha_p \beta_p| = 1$ and $|\alpha_p| = |\beta_p| = 1$, and let $c$, $c'$ be the completely multiplicative functions on
the positive integers with $c(p) = \alpha_p^2$ and $c'(p) = \beta_p^2$. Let

$$\Psi(s) = \Bigl(\sum_{m \ge 1} c(m)\, m \cdot m^{-2s}\Bigr) \Bigl(\sum_{m \ge 1} c'(m)\, m \cdot m^{-2s}\Bigr).$$

Then

$$\Psi(s) \ll \zeta(2s - 1)^2 = \Bigl(\sum_{m \ge 1} m \cdot m^{-2s}\Bigr)^2 .$$

## Depends on

- [Satake pairs with a given local exponent](../../petersson-inner-product-and-l-functions/ramanujan-petersson-conjecture/is-satake-pair.md), for the hypothesis on $\alpha_p, \beta_p$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, condition (C1) of §3 and §4.1, Proposition 2, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). Proposition 2 states (C1), which includes $\Psi(s) \ll \zeta(2s - 1)^2$, for $\Psi(s) = L(f, s) L(f \otimes \lambda, s)$ with $f$ a normalized newform of weight $2$, under the proposition's hypothesis on the order of the zero of $L(f, s)$ at $s = 1$; the source does not state the bound for an arbitrary family of Satake pairs of local exponent $0$.
