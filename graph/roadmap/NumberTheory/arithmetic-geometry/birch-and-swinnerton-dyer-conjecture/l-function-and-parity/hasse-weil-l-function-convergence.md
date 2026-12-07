# Absolute convergence of the Hasse–Weil L-function for Re(s) > 3/2

For every elliptic curve $E$ over $\mathbb{Q}$, the Hasse–Weil Euler product and its expanded Dirichlet series $L(E, s) = \sum_{n \ge 1} a_n n^{-s}$ converge absolutely and uniformly on every half-plane $\operatorname{Re}(s) \ge \frac{3}{2} + \delta$ ($\delta > 0$) and are nonvanishing for $\operatorname{Re}(s) > \frac{3}{2}$.

Let $E$ be an elliptic curve over $\mathbb{Q}$ with local Euler factors $L_p(E, T) = 1 - a_p T + p T^2$ at primes $p$ of good reduction and $L_p(E, T) = 1 - a_p T$ ($a_p \in \{1, -1, 0\}$) at primes of split multiplicative, nonsplit multiplicative, and additive reduction respectively. Define the Hasse–Weil Dirichlet series

$$
L(E, s) = \prod_{p} L_p(E, p^{-s})^{-1} = \sum_{n = 1}^\infty \frac{a_n}{n^s}.
$$

Then for every $\delta > 0$:

1. both the Euler product and the Dirichlet series converge absolutely and uniformly on the half-plane $\operatorname{Re}(s) \ge \frac{3}{2} + \delta$ and represent the same holomorphic function there;
2. $L(E, s) \ne 0$ for all $s \in \mathbb{C}$ with $\operatorname{Re}(s) > \frac{3}{2}$.

## Proof sketch

At every prime $p$ of good reduction, Hasse's bound gives $|a_p| \le 2\sqrt{p}$, so the reciprocal roots $\alpha_p, \beta_p$ of $1 - a_p T + p T^2$ satisfy $|\alpha_p| = |\beta_p| = \sqrt{p}$. By the Hecke recurrence $a_{p^{r+2}} = a_p a_{p^{r+1}} - p a_{p^r}$, induction yields $|a_{p^r}| \le (r + 1) p^{r/2}$, and at bad primes $|a_{p^r}| = |a_p|^r \le 1$. Multiplicativity of $n \mapsto a_n$ then gives $|a_n| \le d(n) n^{1/2}$, where $d(n)$ is the divisor function. Since $d(n) = O_\varepsilon(n^\varepsilon)$ for every $\varepsilon > 0$, $\sum_{n \ge 1} |a_n| n^{-\sigma} < \infty$ uniformly for $\sigma \ge \frac{3}{2} + \delta$. Likewise, over the primes $p$ of good reduction, $\sum_p (|\alpha_p| + |\beta_p|)\, p^{-\sigma} = 2 \sum_p p^{1/2 - \sigma} < \infty$ for $\sigma > \frac{3}{2}$, while the finitely many bad primes contribute finitely many nonvanishing factors, since $|a_p| \le 1$ there, guaranteeing absolute convergence and nonvanishing of the Euler product on $\operatorname{Re}(s) > \frac{3}{2}$.

## Depends on

- [The L-function of a Weierstrass curve over a number field is multiplicative](../../../../AlgebraicGeometry/elliptic-curves/l-functions-of-elliptic-curves/is-multiplicative-lfunction.md), for multiplicativity of the Hasse–Weil coefficients $a_n$
- [Hecke recursion for the L-function of a Weierstrass curve over ℚ at a prime of good reduction](../../../../AlgebraicGeometry/elliptic-curves/l-functions-of-elliptic-curves/lfunction-apply-prime-pow-add-two-of-has.md), for the good-reduction Euler factor and Hecke recursion
- [Prime-power coefficients of the L-function of a Weierstrass curve over ℚ at a prime of bad reduction](../../../../AlgebraicGeometry/elliptic-curves/l-functions-of-elliptic-curves/lfunction-apply-prime-pow-of-not-has-goo.md), for the bad-reduction prime-power coefficients

## Proof depends on

- [Hasse bound](../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/hasse-bound/hasse-bound.md), giving $|a_p| \le 2\sqrt{p}$ at every good prime
- [The L-function of a Weierstrass curve over a number field is multiplicative](../../../../AlgebraicGeometry/elliptic-curves/l-functions-of-elliptic-curves/is-multiplicative-lfunction.md), for multiplying prime-power bounds to $|a_n| \le d(n)n^{1/2}$
- [Hecke recursion for the L-function of a Weierstrass curve over ℚ at a prime of good reduction](../../../../AlgebraicGeometry/elliptic-curves/l-functions-of-elliptic-curves/lfunction-apply-prime-pow-add-two-of-has.md), for the prime-power recurrence at good primes
- [Prime-power coefficients of the L-function of a Weierstrass curve over ℚ at a prime of bad reduction](../../../../AlgebraicGeometry/elliptic-curves/l-functions-of-elliptic-curves/lfunction-apply-prime-pow-of-not-has-goo.md), for $|a_{p^r}| \le 1$ at bad primes

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Appendix C, §16.2, p. 450.
- J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §4, Proposition 4.5, pp. 194–198.
