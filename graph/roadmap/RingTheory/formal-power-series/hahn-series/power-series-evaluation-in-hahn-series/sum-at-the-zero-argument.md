# The evaluation family at zero sums to the constant term

Let $R$ be a commutative ring with identity, $V$ a commutative $R$-algebra, and $\Gamma$ a linearly ordered cancellative commutative additive monoid whose order is invariant under translation. For $f=\sum_{n\geq0}a_nX^n\in R[[X]]$, the Hahn sum of the evaluation family at the zero series of $V[[t^\Gamma]]$ is

$$\sum_{n\geq0}^{\mathrm H} F_0(f)_n=a_0\mathbin{\cdot}1.$$

The right-hand side is the constant Hahn series given by the image of $a_0$ in $V$.

## Related results

- [The evaluation family outside positive order](family-at-nonpositive-order.md)
- [The formal sum from its coefficient slices](https://github.com/facebookresearch/atlas-lean/blob/161e6b24fe3e74b636a9e962153019513a7edcb6/graph/roadmap/RingTheory/formal-power-series/hahn-series/summable-families-of-hahn-series/formal-sum.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.powerSeriesFamily_hsum_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L64 "HahnSeries.SummableFamily.powerSeriesFamily_hsum_zero").
