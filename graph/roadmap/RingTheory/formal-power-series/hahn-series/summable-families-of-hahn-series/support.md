# The support of a formal sum lies in the union of the supports

Let $(f_i)_{i\in I}$ be formally summable over a partially ordered exponent set, with coefficients in a commutative additive monoid. If the formal sum has a nonzero coefficient at $\gamma$, at least one $f_i$ has a nonzero coefficient there. Thus

$$\operatorname{supp}\Bigl(\sum_{i\in I}f_i\Bigr)\subseteq\bigcup_{i\in I}\operatorname{supp}(f_i).$$

## Remarks

- [The formal sum from its coefficient slices](formal-sum.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), author PDF dated 9 December 2008, §3.1, proof of Proposition 6(e), p. 5, for the support containment of a block sum in the additive group setting. The pinned statement applies to the entire family over an additive monoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.support_hsum_subset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L204 "HahnSeries.SummableFamily.support_hsum_subset").
