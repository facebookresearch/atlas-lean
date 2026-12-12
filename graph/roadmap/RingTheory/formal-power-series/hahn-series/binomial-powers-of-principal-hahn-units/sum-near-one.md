# The binomial sum is again one plus a positive-order series

Let $R$ be a commutative binomial ring with identity, $A$ a commutative $R$-algebra, and $G$ a linearly ordered additive commutative monoid in which translation preserves and reflects order. If $x$ is a Hahn series over $A$ on $G$ with $x-1$ of strictly positive order, then for every $s\in R$ its formal binomial sum satisfies

$$\operatorname{ord}\!\left(\sum_{n\ge0}\binom{s}{n}(x-1)^n-1\right)>0.$$

The inequality concerns the **difference from one**, not the sum itself. Order is the least support exponent, with $\operatorname{ord}(0)=+\infty$. No topology is needed to interpret the formal sum.

## Related results

- [The formal sum from its coefficient slices](https://github.com/facebookresearch/atlas-lean/blob/161e6b24fe3e74b636a9e962153019513a7edcb6/graph/roadmap/RingTheory/formal-power-series/hahn-series/summable-families-of-hahn-series/formal-sum.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.orderTop_hsum_binomialFamily_pos](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Binomial.lean#L76 "HahnSeries.SummableFamily.orderTop_hsum_binomialFamily_pos").
