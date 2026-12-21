# Relabeling a summable Hahn family preserves its sum

Suppose $s=(s_i)_{i\in I}$ is formally summable, with exponents in a partially ordered set and coefficients in a commutative additive monoid. Given a bijection $e:I\to J$, use $t_j=s_{e^{-1}(j)}$ as the family on $J$. Its formal sum satisfies

$$\sum_{j\in J}t_j=\sum_{i\in I}s_i.$$

The inverse bijection appears in the entry at $j$.

## Remarks

- [The formal sum from its coefficient slices](formal-sum.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), author PDF dated 9 December 2008, §3.1, Proposition 6(d), p. 5, for invariance under bijective reindexing. The formal statement allows additive monoid coefficients.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.hsum_equiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L273 "HahnSeries.SummableFamily.hsum_equiv").
