# Tiling by finite sets of 2×2 local patterns is undecidable

Let $B=\{0,1\}^2\subset\mathbb Z^2$. An input consists of a finite alphabet $\Omega$, which is not fixed in advance, and a finite set $Y\subseteq\Omega^B$ of $2\times2$ local patterns. Say that $Y$ tiles the plane if there is a configuration $x\in\Omega^{\mathbb Z^2}$ such that, for every $v\in\mathbb Z^2$, the restriction of $x$ to $v+B$, translated back to $B$, belongs to $Y$.

There is no algorithm that decides from $Y$ whether $Y$ tiles the plane.

Indeed, from a finite set of Wang tiles, take the tiles themselves as the alphabet and let $Y$ consist of exactly the $2\times2$ arrays in which every horizontally or vertically adjacent pair has matching edge colors. This construction is finite and effective. A plane coloring has every $2\times2$ block in $Y$ if and only if it is a Wang tiling, so a decision procedure for these local-pattern sets would decide the Wang tiling problem.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)

## Sources

- S. Goldstein, T. Kuna, J. L. Lebowitz and E. R. Speer, *Translation invariant extensions of finite volume measures*, Journal of Statistical Physics 166 (2017), 765–782, [doi:10.1007/s10955-016-1595-8](https://doi.org/10.1007/s10955-016-1595-8), Section 7, Theorem 18, p. 23 of [arXiv:1508.04448v2](https://arxiv.org/abs/1508.04448v2). The paper attributes the result to Berger and states, citing Schlijper [30], that Berger's Wang-tile theorem implies the $2\times2$ local-pattern form above.
- A. G. Schlijper, *Tiling problems and undecidability in the cluster variation method*, Journal of Statistical Physics 50 (1988), 689–714, [doi:10.1007/BF01026496](https://doi.org/10.1007/BF01026496), cited as reference [30] by Goldstein et al.; not read directly.
