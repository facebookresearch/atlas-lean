# Formal summation agrees with summation over a finite family support

Let $I$ be an index set and let $f$ assign a Hahn series to each $i\in I$, with partially ordered exponents and coefficients in a commutative additive monoid. Suppose $E=\{i\in I:f_i\ne0\}$ is finite. For $f$ regarded as a formally summable family, its formal sum is the ordinary finite sum

$$\sum_{i\in E} f_i.$$

It is the number of nonzero **series** in this hypothesis that is finite. Individual series need not have finite exponent support.

## Remarks

- [The formal sum from its coefficient slices](formal-sum.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), author PDF dated 9 December 2008, §3.1, (2), p. 4 and Proposition 6(a)–(c), pp. 4–5, for agreement with finite addition in the group setting. The pinned theorem is stated for a finitely supported function into the Hahn series.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.hsum_ofFinsupp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L598 "HahnSeries.SummableFamily.hsum_ofFinsupp").
