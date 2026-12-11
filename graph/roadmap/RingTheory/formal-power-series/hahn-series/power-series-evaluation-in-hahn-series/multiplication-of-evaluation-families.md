# The product rule for sums of evaluation families

Let $R$ be a commutative ring with identity, $V$ a commutative $R$-algebra, and $\Gamma$ a linearly ordered cancellative commutative additive monoid whose order is invariant under translation. Let $f,g\in R[[X]]$ and $x\in V[[t^\Gamma]]$. Write $F_x(f)$ for the evaluation family: if $x$ has positive order its terms are the coefficients of $f$ times the corresponding powers of $x$; otherwise the family uses the zero argument. The sum for the product series satisfies

$$\sum_{k\geq0}^{\mathrm H} F_x(fg)_k=\sum_{(i,j)\in\mathbb N^2}^{\mathrm H} F_x(f)_i\,F_x(g)_j.$$

The right side is indexed by ordered pairs of nonnegative integers; the left side has just one index.

## Related results

- [The terms of a power series at a positive-order Hahn series](terms-at-positive-order.md)
- [The evaluation family outside positive order](family-at-nonpositive-order.md)
- [A summable Hahn family indexed by pairs of factors](https://github.com/facebookresearch/atlas-lean/blob/161e6b24fe3e74b636a9e962153019513a7edcb6/graph/roadmap/RingTheory/formal-power-series/hahn-series/summable-families-of-hahn-series/product-family.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), 9 December 2008, §3.4, Corollary 16(a), p. 8, for multiplicativity of substitution with infinitesimal arguments over a common coefficient ring. The all-argument identity of these two Hahn sums with scalar extension is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.hsum_powerSeriesFamily_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L116 "HahnSeries.SummableFamily.hsum_powerSeriesFamily_mul").
