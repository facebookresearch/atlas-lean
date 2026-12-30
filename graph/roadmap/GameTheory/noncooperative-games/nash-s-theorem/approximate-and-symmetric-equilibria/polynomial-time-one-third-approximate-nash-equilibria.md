# Deligkas–Fasoulakis–Markakis polynomial-time 1/3-approximate Nash equilibria

Let $n \ge 1$ and let $(R, C)$ be an $n \times n$ [explicit bimatrix game with rational payoffs](../../explicit-bimatrix.md) whose payoff matrices $R$ and $C$ have all entries in $[0, 1]$: at a mixed profile $(x, y) \in \Delta_n \times \Delta_n$ the row player receives $x^\top R y$ and the column player $x^\top C y$, where $\Delta_n$ is the set of probability vectors in $\mathbb{R}^n$ and $e_i$ is the $i$-th unit vector. For every constant $\delta > 0$ there is an algorithm that, given $(R, C)$, computes in time polynomial in the [size](../../size-2.md) of $(R, C)$ a profile $(x, y)$ that is a $(\tfrac13 + \delta)$-[approximate Nash equilibrium](additive-approximate-nash-equilibrium.md): for every row $i$ and every column $j$,

$$
x^\top R y \ge e_i^\top R y - \tfrac13 - \delta \qquad \text{and} \qquad x^\top C y \ge x^\top C e_j - \tfrac13 - \delta .
$$

The source states the result for real payoff matrices with entries in $[0, 1]$ and does not fix a model of computation; its algorithm solves linear programs, so the statement is read for rational payoffs.

## Remarks

The source's claims beyond the statement above. The algorithm keeps the descent phase of the [Tsaknakis–Spirakis method](tsaknakis-spirakis-descent-phase.md) and replaces the last two cases of its strategy construction, where that method only reaches $0.3393 + \delta$, using best responses to mixtures of the stationary and dual strategies (§1 and §4). Earlier polynomial-time guarantees were $3/4$ (Kontogiannis, Panagopoulou and Spirakis), $1/2$ ([Daskalakis, Mehta and Papadimitriou](daskalakis-mehta-papadimitriou-1-2-approximate-nash-equilibrium.md)), about $0.382$ (the same authors), $0.364$ (Bosse, Byrka and Markakis) and $0.3393 + \delta$ (Tsaknakis and Spirakis) (§1). The source describes finding the smallest constant achievable in polynomial time as a basic question of algorithmic game theory that it leaves unresolved (§1), and points out that this upper bound is far from the quasi-polynomial lower bound for some small constant under the PPAD version of the exponential-time hypothesis (§1 and §5); see [quasi-polynomial time for approximate two-player Nash equilibria](../complexity-of-nash-equilibria-ppad-and-cls/approximate-nash-quasipolynomial-tight.md). Combined with the reduction of Bosse, Byrka and Markakis, the algorithm gives $(0.6 + \delta)$-approximate Nash equilibria of three-player games and $(5/7 + \delta)$-approximate ones of four-player games (§5). Li and Li report a polynomial-time algorithm with guarantee about $0.30954 + \delta$ (§1 and Theorem 1); that source is an unrefereed preprint.

## Depends on

- [Explicit bimatrix game with rational payoffs](../../explicit-bimatrix.md)
- [Size of an explicit bimatrix game](../../size-2.md)
- [Additive approximate Nash equilibrium](additive-approximate-nash-equilibrium.md)

## Proof depends on

- [The Tsaknakis–Spirakis descent phase runs in polynomial time](tsaknakis-spirakis-descent-runs-in-polynomial-time.md)
- [Dual bound on the maximum regret at the output of the Tsaknakis–Spirakis descent](dual-bound-on-the-maximum-regret-after-the-descent.md)
- [Bound on the maximum regret in terms of the Tsaknakis–Spirakis parameters](regret-bound-in-terms-of-the-dual-parameters.md)
- [The first three cases of the Tsaknakis–Spirakis construction give (1/3 + δ)-approximate Nash equilibria](first-three-cases-of-the-tsaknakis-spirakis-construction.md)
- [Strong LP duality over finite index types](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/linear-programming-duality-over-finite-index-typ/strong-linear-programming-duality-of-fin.md), for the dual solutions with $P = 0$ or $P = 1$

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31; numbering and pages of arXiv:2204.11525v2: §2, pp. 3–4, for the game, regrets and $\varepsilon$-Nash equilibria; Theorem 2, p. 8, with the improved strategy construction of §4; §1, p. 2, and §5, p. 15, for the earlier guarantees, the open question and the consequences for three and four players. <https://arxiv.org/abs/2204.11525v2>
- D. Li and H. Li, *A simple algorithm breaking the 1/3 barrier for approximate Nash equilibria in bimatrix games*, arXiv:2610.05317v1 (2026), §1 and Theorem 1, p. 2; an unrefereed preprint, cited only in the remarks. <https://arxiv.org/abs/2610.05317v1>
