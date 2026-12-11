# The logarithmic derivative at $1$ of the partial Euler product

For each prime $p$ let $\alpha_p, \beta_p, \alpha'_p, \beta'_p$ be complex numbers satisfying Oesterlé's condition (C2), $|\alpha_p|, |\beta_p|, |\alpha'_p|, |\beta'_p| \le \sqrt p$, let

$$G_p(s) = \frac{(1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})}{(1 + \alpha'_p p^{-s})(1 + \beta'_p p^{-s})}$$

be the Euler factors and, for real $U$, $G(U, s) = \prod_{p < U} G_p(s)$ the product over the primes $p < U$. Let $V \ge e^2$ and let $P$ be a finite set of primes such that every $p \in P$ has $p < U$ and $\alpha'_p = \beta'_p = 0$. Suppose that every prime $p < U$ outside $P$ satisfies $p \ge V$ or $G_p \equiv 1$, and that at most one prime $p < U$ outside $P$ has $G_p \not\equiv 1$. Here $G_p\equiv 1$ means $G_p(s)=1$ for every $s\in\mathbb C$, with the displayed quotient assigned the value $0$ wherever its denominator vanishes.

**Lemma (general form of Oesterlé's (3.5.3)).** $\operatorname{Re}\bigl(G'(U, 1)/G(U, 1)\bigr) \ge \sum_{p \in P} \operatorname{Re}\bigl(G_p'(1)/G_p(1)\bigr) - \alpha_3$ with
$\alpha_3 = 4V^{-1/2} \log V/(1 - V^{-1})$, where $'$ is the derivative in $s$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (pp. 318–319),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): (3.5.3) in the imaginary quadratic discriminant setting. The form above allows any $P$ and $V$ satisfying the stated hypotheses.
