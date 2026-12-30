# Strategy construction of the Tsaknakis–Spirakis algorithm

Let $(R, C)$ be an $n \times n$ bimatrix game, $\delta > 0$, $(x_s, y_s)$ an output of the [descent phase](tsaknakis-spirakis-descent-phase.md), and $w$, $z$, $\lambda$ and $\mu$ the dual strategies and parameters of an optimal solution of the [dual program](tsaknakis-spirakis-dual-program-and-dual-strategies.md) at $(x_s, y_s)$ with $0 < P < 1$; let $g$ be the [maximum regret](regrets-and-maximum-regret-of-a-bimatrix-profile.md). The strategy construction returns a profile according to the first of the following cases that applies.

1. If $\min\{\lambda, \mu\} \le \tfrac12$: the profile $(x_s, y_s)$.
2. If $\min\{\lambda, \mu\} \ge \tfrac23$: the profile $(w, z)$.
3. If $\min\{\lambda, \mu\} > \tfrac12$ and $\max\{\lambda, \mu\} \le \tfrac23$: the profile $(x_s, y_s)$.
4. If $\lambda \ge \mu$: whichever of $(x_s, y_s)$ and

    $$\Bigl(\tfrac{1}{1 + \lambda - \mu}\, w + \tfrac{\lambda - \mu}{1 + \lambda - \mu}\, x_s,\ z\Bigr)$$

    has the smaller maximum regret $g$, either one if they tie.
5. If $\lambda < \mu$: whichever of $(x_s, y_s)$ and

    $$\Bigl(w,\ \tfrac{1}{1 + \mu - \lambda}\, z + \tfrac{\mu - \lambda}{1 + \mu - \lambda}\, y_s\Bigr)$$

    has the smaller maximum regret, either one if they tie.

The Tsaknakis–Spirakis algorithm runs the descent phase from an initial profile and then the strategy construction.

## Depends on

- [Regrets and maximum regret of a mixed profile in a bimatrix game](regrets-and-maximum-regret-of-a-bimatrix-profile.md)
- [Descent phase of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-descent-phase.md)
- [Dual program and dual strategies of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-dual-program-and-dual-strategies.md)

## Proof depends on

None (definition).

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31 (not read; unverified); read in arXiv:2204.11525v2, <https://arxiv.org/abs/2204.11525v2>: §3, the strategy-construction phase, p. 6, and the start of the descent phase from an arbitrary profile, p. 5.
- H. Tsaknakis and P. G. Spirakis, *An optimization approach for approximate Nash equilibria*, Internet Mathematics 5(4) (2008), 365–382, whose algorithm the source presents in §3 (not read; unverified). <https://doi.org/10.1080/15427951.2008.10129172>
