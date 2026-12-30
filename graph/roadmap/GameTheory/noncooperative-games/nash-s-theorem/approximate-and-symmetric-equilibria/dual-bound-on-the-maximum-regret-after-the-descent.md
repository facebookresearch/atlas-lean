# Dual bound on the maximum regret at the output of the Tsaknakis–Spirakis descent

Let $(R, C)$ be an $n \times n$ bimatrix game whose entries all lie in $[0, 1]$, let $\delta > 0$, let $(x_s, y_s)$ be an output of the [descent phase](tsaknakis-spirakis-descent-phase.md), and let $w$, $z$ and $P$ come from an optimal solution of the [dual program](tsaknakis-spirakis-dual-program-and-dual-strategies.md) at $(x_s, y_s)$ with $0 < P < 1$. Then, with $g$ the [maximum regret](regrets-and-maximum-regret-of-a-bimatrix-profile.md), for every profile $(x', y') \in \Delta_n \times \Delta_n$,

$$g(x_s, y_s) \le P\bigl(R(w, y') - R(x', y_s) - R(x_s, y') + R(x_s, y_s)\bigr) + (1 - P)\bigl(C(x', z) - C(x', y_s) - C(x_s, y') + C(x_s, y_s)\bigr) + \delta.$$

## Depends on

- [Regrets and maximum regret of a mixed profile in a bimatrix game](regrets-and-maximum-regret-of-a-bimatrix-profile.md)
- [Descent phase of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-descent-phase.md)
- [Dual program and dual strategies of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-dual-program-and-dual-strategies.md)

## Proof depends on

- [Strong LP duality over finite index types](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/linear-programming-duality-over-finite-index-typ/strong-linear-programming-duality-of-fin.md), for the equality of the optimal values of the primal and dual programs

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31 (not read; unverified); read in arXiv:2204.11525v2, <https://arxiv.org/abs/2204.11525v2>: §3, Lemma 2 with its proof, pp. 6–7, which the source says is implied by the work of Tsaknakis and Spirakis.
- H. Tsaknakis and P. G. Spirakis, *An optimization approach for approximate Nash equilibria*, Internet Mathematics 5(4) (2008), 365–382, as credited by the source (not read; unverified). <https://doi.org/10.1080/15427951.2008.10129172>
