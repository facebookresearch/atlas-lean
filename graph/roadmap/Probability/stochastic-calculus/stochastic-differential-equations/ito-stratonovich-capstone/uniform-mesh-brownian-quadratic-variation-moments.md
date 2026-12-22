# Exact mean and variance of uniform-mesh Brownian quadratic variation

For standard Brownian motion $(B_t)_{t \ge 0}$ on $[0, T]$ ($T > 0$) and the uniform partition $t_k = kT/n$ ($n \ge 1$), the realized quadratic variation $Q_n$ has exact mean $\mathbb{E}[Q_n] = T$ and variance $\operatorname{Var}(Q_n) = 2T^2/n$, yielding explicit $L^2$ convergence $Q_n \to T$ at rate $O(n^{-1/2})$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$ on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$. Fix a horizon $T > 0$ and an integer $n \ge 1$, set $h = T/n$ and $t_k = kh$ for $0 \le k \le n$, and write $\Delta B_k = B_{t_{k+1}} - B_{t_k}$ for $0 \le k \le n - 1$. Define the uniform-mesh realized quadratic variation

$$
Q_n = \sum_{k=0}^{n-1} (B_{t_{k+1}} - B_{t_k})^2 = \sum_{k=0}^{n-1} (\Delta B_k)^2.
$$

Then the increments $\Delta B_0, \dots, \Delta B_{n-1}$ are independent $\mathcal{N}(0, h)$ random variables, and:

1. **Exact mean:** $\mathbb{E}[(\Delta B_k)^2] = h$, so

    $$
    \mathbb{E}[Q_n] = \sum_{k=0}^{n-1} \frac{T}{n} = T.
    $$

2. **Exact variance:** writing $\Delta B_k = \sqrt{h}\, Z_k$ with $Z_k \sim \mathcal{N}(0, 1)$, the Gaussian fourth moment $\mathbb{E}[Z_k^4] = 3$ gives $\operatorname{Var}((\Delta B_k)^2) = 2h^2$, and independence yields

    $$
    \operatorname{Var}(Q_n) = \mathbb{E}\bigl[(Q_n - T)^2\bigr] = \sum_{k=0}^{n-1} 2h^2 = 2n \left(\frac{T}{n}\right)^2 = \frac{2T^2}{n}.
    $$

3. **Quantitative $L^2$ convergence:** $\|Q_n - T\|_{L^2(\mathbb{P})} = \sqrt{2/n}\, T$, a rate for the limit $Q_n \to T$ of [Quadratic variation of Brownian motion](../../construction-of-brownian-motion/quadratic-variation-of-brownian-motion/tendsto-e-lp-norm-sum-sq-sub.md).

## Depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Quadratic variation of Brownian motion](../../construction-of-brownian-motion/quadratic-variation-of-brownian-motion/tendsto-e-lp-norm-sum-sq-sub.md)

## Proof depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Fourth moment of a centered Gaussian](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/integral-pow-four-gaussian-real.md)
- [Quadratic variation of Brownian motion](../../construction-of-brownian-motion/quadratic-variation-of-brownian-motion/tendsto-e-lp-norm-sum-sq-sub.md)

## Sources

- J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in Mathematics 274, Springer (2016), [Springer](https://link.springer.com/book/10.1007/978-3-319-31089-3), Chapter 2, Proposition 2.9 and Chapter 4, Theorem 4.9.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 1, Section 1.5, Theorem 1.5.8.
- D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of Kansas, <http://web.archive.org/web/20250909115259/https://nualart.ku.edu/Course.pdf>, proof of Proposition 3.2.
- G. F. Lawler, *Stochastic Calculus: An Introduction with Applications*, [author's draft revised 15 February 2023](https://www.math.uchicago.edu/~lawler/finbook.pdf#page=69), Section 2.8, p. 63, computes the exact mean and variance for $T = 1$.
