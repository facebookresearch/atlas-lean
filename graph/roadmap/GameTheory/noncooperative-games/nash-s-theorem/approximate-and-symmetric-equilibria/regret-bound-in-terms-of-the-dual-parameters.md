# Bound on the maximum regret in terms of the Tsaknakis–Spirakis parameters

Let $(R, C)$ be an $n \times n$ bimatrix game whose entries all lie in $[0, 1]$, let $\delta > 0$, let $(x_s, y_s)$ be an output of the [descent phase](tsaknakis-spirakis-descent-phase.md), and let $P$, $\lambda$ and $\mu$ come from an optimal solution of the [dual program](tsaknakis-spirakis-dual-program-and-dual-strategies.md) at $(x_s, y_s)$ with $0 < P < 1$. Let $g$ be the [maximum regret](regrets-and-maximum-regret-of-a-bimatrix-profile.md).

1. $g(x_s, y_s) \le \min\{P\lambda,\ (1 - P)\mu\} + \delta$.
2. If $\lambda \le 0$ or $\mu \le 0$, then $(x_s, y_s)$ is a $\delta$-[approximate Nash equilibrium](additive-approximate-nash-equilibrium.md).
3. If $\lambda > 0$ and $\mu > 0$, then

    $$g(x_s, y_s) \le \frac{\lambda\mu}{\lambda + \mu} + \delta \le \frac{\lambda + \mu}{4} + \delta.$$

## Depends on

- [Regrets and maximum regret of a mixed profile in a bimatrix game](regrets-and-maximum-regret-of-a-bimatrix-profile.md)
- [Descent phase of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-descent-phase.md)
- [Dual program and dual strategies of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-dual-program-and-dual-strategies.md)
- [Additive approximate Nash equilibrium](additive-approximate-nash-equilibrium.md)

## Proof depends on

- [Dual bound on the maximum regret at the output of the Tsaknakis–Spirakis descent](dual-bound-on-the-maximum-regret-after-the-descent.md)
- [Twice a product is at most the sum of the squares](../../../../Algebra/ordered-algebraic-structures/ordered-rings-and-fields/order-compatibility-for-semirings/twice-a-product-and-the-sum-of-squares.md), for $\lambda\mu/(\lambda + \mu) \le (\lambda + \mu)/4$

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31 (not read; unverified); read in arXiv:2204.11525v2, <https://arxiv.org/abs/2204.11525v2>: §3, Lemma 3 with its proof and Corollary 1 with its proof, p. 7; the source credits Lemma 3 to Tsaknakis and Spirakis.
- H. Tsaknakis and P. G. Spirakis, *An optimization approach for approximate Nash equilibria*, Internet Mathematics 5(4) (2008), 365–382, as credited by the source (not read; unverified). <https://doi.org/10.1080/15427951.2008.10129172>
