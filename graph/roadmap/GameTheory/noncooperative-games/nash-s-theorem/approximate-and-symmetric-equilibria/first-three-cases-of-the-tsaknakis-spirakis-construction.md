# The first three cases of the Tsaknakis–Spirakis construction give (1/3 + δ)-approximate Nash equilibria

Let $(R, C)$ be an $n \times n$ bimatrix game whose entries all lie in $[0, 1]$, let $\delta > 0$, let $(x_s, y_s)$ be an output of the [descent phase](tsaknakis-spirakis-descent-phase.md), and let $w$, $z$, $\lambda$ and $\mu$ come from an optimal solution of the [dual program](tsaknakis-spirakis-dual-program-and-dual-strategies.md) at $(x_s, y_s)$ with $0 < P < 1$. If one of Cases 1, 2 and 3 of the [strategy construction](tsaknakis-spirakis-strategy-construction.md) applies, that is, if $\min\{\lambda, \mu\} \le \tfrac12$, or $\min\{\lambda, \mu\} \ge \tfrac23$, or $\tfrac12 < \min\{\lambda, \mu\}$ and $\max\{\lambda, \mu\} \le \tfrac23$, then the profile it returns is a $(\tfrac13 + \delta)$-[approximate Nash equilibrium](additive-approximate-nash-equilibrium.md).

## Depends on

- [Descent phase of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-descent-phase.md)
- [Dual program and dual strategies of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-dual-program-and-dual-strategies.md)
- [Strategy construction of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-strategy-construction.md)
- [Additive approximate Nash equilibrium](additive-approximate-nash-equilibrium.md)

## Proof depends on

- [Bound on the maximum regret in terms of the Tsaknakis–Spirakis parameters](regret-bound-in-terms-of-the-dual-parameters.md)
- [Regrets and maximum regret of a mixed profile in a bimatrix game](regrets-and-maximum-regret-of-a-bimatrix-profile.md), for the regrets at $(w, z)$

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31 (not read; unverified); read in arXiv:2204.11525v2, <https://arxiv.org/abs/2204.11525v2>: §3, Lemma 4 with its proof, p. 7, and the bounds on $\lambda$, $\mu$, $R(w, z)$ and $C(w, z)$ stated before the strategy-construction phase, p. 6; the source credits Lemma 4 to Tsaknakis and Spirakis.
- H. Tsaknakis and P. G. Spirakis, *An optimization approach for approximate Nash equilibria*, Internet Mathematics 5(4) (2008), 365–382, as credited by the source (not read; unverified). <https://doi.org/10.1080/15427951.2008.10129172>
