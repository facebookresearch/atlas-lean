# Tsaknakis–Spirakis polynomial-time 0.3393-approximate Nash equilibria

Let $n \ge 1$ and let $(R, C)$ be an $n \times n$ [explicit bimatrix game with rational payoffs](../../explicit-bimatrix.md) whose entries all lie in $[0, 1]$. For every rational $\delta > 0$, the [Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-strategy-construction.md) for $\delta$, started at a pure profile, computes, in time polynomial in the [size](../../size-2.md) of $(R, C)$, a $(0.3393 + \delta)$-[approximate Nash equilibrium](additive-approximate-nash-equilibrium.md).

This is the source's Theorem 1, stated for real payoff matrices with entries in $[0, 1]$, a constant $\delta$ and an arbitrary initial profile, read here for rational payoffs and a pure initial profile, and, like the strategy construction, for dual solutions with $0 < P < 1$. The source fixes no model of computation and does not say which optimal solutions of the linear programs the algorithm takes; it claims neither the time bound nor the guarantee $0.3393 + \delta$ for every choice of them.

## Remarks

The source's claims beyond the statement above. The guarantee $0.3393 + \delta$ stayed the best one known in polynomial time for fifteen years (§1, p. 2). Chen, Deng, Huang, Li and Li show that the analysis of the algorithm in Cases 4 and 5 of the strategy construction is tight (§1, p. 2, and §3, p. 7).

## Expansion

The source cites Tsaknakis and Spirakis (2008) for this theorem and gives no proof; the proof is in that paper, not read here. The source itself proves the guarantee $\tfrac13 + \delta$ in Cases 1–3 of the strategy construction ([first three cases](first-three-cases-of-the-tsaknakis-spirakis-construction.md)). A good expansion adds a page for the guarantee $0.3393 + \delta$ in Cases 4 and 5, and one for the polynomial running time of the strategy construction.

## Depends on

- [Explicit bimatrix game with rational payoffs](../../explicit-bimatrix.md)
- [Size of an explicit bimatrix game](../../size-2.md)
- [Additive approximate Nash equilibrium](additive-approximate-nash-equilibrium.md)
- [Strategy construction of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-strategy-construction.md)
- [Descent phase of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-descent-phase.md)
- [Dual program and dual strategies of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-dual-program-and-dual-strategies.md)

## Proof depends on

Dependencies not recorded.

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31 (not read; unverified); read in arXiv:2204.11525v2, <https://arxiv.org/abs/2204.11525v2>: §3, Theorem 1, p. 6, which the source credits to Tsaknakis and Spirakis; §1, p. 2, and §3, p. 7, for the remarks.
- H. Tsaknakis and P. G. Spirakis, *An optimization approach for approximate Nash equilibria*, Internet Mathematics 5(4) (2008), 365–382, as credited by the source (not read; unverified). <https://doi.org/10.1080/15427951.2008.10129172>
- Z. Chen, X. Deng, W. Huang, H. Li and Y. Li, *On tightness of the Tsaknakis–Spirakis algorithm for approximate Nash equilibrium*, Proceedings of SAGT 2021, LNCS 12885, 97–111, as cited by the source (not read; unverified).
