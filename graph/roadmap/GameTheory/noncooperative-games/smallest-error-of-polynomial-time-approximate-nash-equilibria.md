# Smallest error of polynomial-time approximate Nash equilibria of bimatrix games (open problem)

This page records the open question of the best approximation guarantee that a polynomial-time algorithm can achieve for Nash equilibria of bimatrix games.

- **Question:** Let $\varepsilon^\ast$ be the infimum of the constants $\varepsilon \ge 0$ for which some algorithm, given an $n \times n$ [explicit bimatrix game with rational payoffs](explicit-bimatrix.md) whose payoff matrices have all entries in $[0, 1]$, computes an $\varepsilon$-[approximate Nash equilibrium](nash-s-theorem/approximate-and-symmetric-equilibria/additive-approximate-nash-equilibrium.md) of it in time polynomial in its [size](size-2.md). What is the value of $\varepsilon^\ast$?

The [polynomial-time $(1/3 + \delta)$-approximation of Deligkas, Fasoulakis and Markakis](nash-s-theorem/approximate-and-symmetric-equilibria/polynomial-time-one-third-approximate-nash-equilibria.md), valid for every constant $\delta > 0$, gives $\varepsilon^\ast \le 1/3$. Under the PPAD version of the exponential-time hypothesis, some constant $\varepsilon_0 > 0$ requires quasi-polynomial time ([quasi-polynomial time for approximate two-player Nash equilibria](nash-s-theorem/complexity-of-nash-equilibria-ppad-and-cls/approximate-nash-quasipolynomial-tight.md)), so that $\varepsilon^\ast \ge \varepsilon_0$ under that hypothesis; Deligkas, Fasoulakis and Markakis (§5) point to the large gap between the two bounds.

This page states the open question and asserts neither its answer nor any bound beyond the linked results.

## What would settle it

From above, a polynomial-time algorithm whose guarantee is a constant below $1/3$ for all such games, established in a refereed source, would improve the bound; from below, a lower bound proving that some explicit constant cannot be reached in polynomial time would be a barrier. Reaching every fixed $\varepsilon > 0$ in polynomial time is ruled out under the PPAD version of the exponential-time hypothesis by the quasi-polynomial page linked above. The exact value of $\varepsilon^\ast$ needs matching bounds. Nash's existence theorem gives no efficient algorithm by itself (Deligkas, Fasoulakis and Markakis, §1).

## Depends on

- [Explicit bimatrix game with rational payoffs](explicit-bimatrix.md)
- [Size of an explicit bimatrix game](size-2.md)
- [Additive approximate Nash equilibrium](nash-s-theorem/approximate-and-symmetric-equilibria/additive-approximate-nash-equilibrium.md)

## Proof depends on

None.

## Status

As of 2026-12-28, from the sources below, read on 28 December 2026; this page does not certify any later status.

- Deligkas, Fasoulakis and Markakis (§1, p. 2, and §5, p. 15) describe the smallest constant reachable in polynomial time as an unresolved basic question of algorithmic game theory, obtain $1/3 + \delta$ for every constant $\delta > 0$, and recall that the earlier record, $0.3393 + \delta$ by Tsaknakis and Spirakis, had stood for fifteen years.
- Li and Li (§1, pp. 1–2) list $1/3 + \delta$ as the best guarantee before their work and report an algorithm that runs in polynomial time and reaches about $0.30954 + \delta$ (Theorem 1, p. 2). Their preprint is unrefereed and is cited for status context only.
- Both sources recall Rubinstein's result that, under the PPAD version of the exponential-time hypothesis, quasi-polynomial time is needed for sufficiently small constant errors (Deligkas, Fasoulakis and Markakis, §1, p. 2; Li and Li, §1, p. 1); see the quasi-polynomial page linked above.

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31; numbering and pages of arXiv:2204.11525v2: §1, p. 2, and §5, p. 15. <https://arxiv.org/abs/2204.11525v2>
- D. Li and H. Li, *A simple algorithm breaking the 1/3 barrier for approximate Nash equilibria in bimatrix games*, arXiv:2610.05317v1 (2026; unrefereed preprint, cited for status context only): §1, pp. 1–2, and Theorem 1, p. 2. <https://arxiv.org/abs/2610.05317v1>
