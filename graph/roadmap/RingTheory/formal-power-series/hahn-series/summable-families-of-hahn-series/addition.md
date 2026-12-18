# Formal summation preserves pointwise addition

Let $s$ and $t$ be two formally summable families of Hahn series on the same index set $I$. Their exponent set is partially ordered and their coefficients lie in a commutative additive monoid. Then

$$\sum_{i\in I}(s_i+t_i)=\Bigl(\sum_{i\in I}s_i\Bigr)+\Bigl(\sum_{i\in I}t_i\Bigr),$$

where the three sums indexed by $I$ are formal Hahn sums.

## Remarks

- [The formal sum from its coefficient slices](formal-sum.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), author PDF dated 9 December 2008, §3.1, (2) on p. 4 and Proposition 6(c),(e) on p. 5 for summing and grouping in the additive group setting; the pinned theorem states additivity for two families on the same index set with monoid coefficients.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.hsum_add](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L212 "HahnSeries.SummableFamily.hsum_add").
