# Computing stepwise removal tiling formulas from quadrant instances

Present a [quadrant tiling instance](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $P$ by a tile count $m$ and two Boolean tables on $\{1,\ldots,m\}^2$ for the allowed horizontal and vertical pairs. Present a finite set of [Wang tiles](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) by a list $L=(T_1,\ldots,T_n)$ of distinct quadruples of natural numbers in north, east, south, west order. Such a list tiles the quadrant if it admits a tiling of $\mathbb N^2$ matching east to west and north to south, with no prescribed tile at the origin. Both presentations allow empty tile sets. Fix natural-number codes for each presentation with computable encoding, code recognition and decoding.

Fix a Gödel numbering of [stepwise removal formulas](../formula-2.md) with indices $u,r$ and letters $p_0,p_1,\ldots$ in which letter codes are computable from their indices and each constructor's output code is computable from the codes of its arguments. Write $\varphi_L$ for the [tiling formula](tiling-formula.md) in list order with $t_i=p_i$ for $1\le i\le n$.

The translation

$$
P \longmapsto L \longmapsto \ulcorner\varphi_L\urcorner
$$

can be performed by two total computable functions on natural numbers. The first sends the code of $P$ to the code of a list $L$ that tiles the quadrant if and only if $P$ has a solution. The second computes the code of $\varphi_L$ from the code of any Wang tile list $L$, whether or not the first function produces it. On invalid inputs the first function returns the code of the empty list and the second the code of $\bot$.

## Depends on

- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Formula](../formula-2.md)
- [The stepwise removal tiling formula of a set of tile types](tiling-formula.md)

## Proof depends on

None.

## Expansion

Separate the conversion of matching tables to Wang tiles, including preservation and reflection of quadrant tilability, from the computation of the six conjuncts on an arbitrary tile list.

## Sources

- J. van Benthem, K. Mierzewski and F. Zaffora Blando, *The Modal Logic of Stepwise Removal*, [arXiv:2103.05117v1](https://arxiv.org/abs/2103.05117v1) (2021, marked forthcoming in *The Review of Symbolic Logic* on p. 1), §2, p. 4, and §5.2, proof of Theorem 5.3, p. 23, for the universal modality and the six conjuncts only. The two-stage computability result with these coding conventions is derived here.
