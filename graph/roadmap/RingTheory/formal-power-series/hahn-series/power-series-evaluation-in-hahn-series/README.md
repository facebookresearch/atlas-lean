# Evaluating an ordinary power series at a Hahn series

Substitution of $x$ for $X$ in $\sum_n a_n X^n$ is a formal operation when $x$ has positive order: each Hahn coefficient receives only finitely many nonzero contributions. This is the usual substitution case. The evaluation map below is defined for every argument by using the constant term when the order is nonpositive. It does not extend ordinary substitution at such an argument.

## Forming the family

- [The terms of a power series at a positive-order Hahn series](terms-at-positive-order.md)
- [The evaluation family outside positive order](family-at-nonpositive-order.md)
- [The evaluation family at zero sums to the constant term](sum-at-the-zero-argument.md)
- [The product rule for sums of evaluation families](multiplication-of-evaluation-families.md)

## Evaluating and reading coefficients

- [Evaluation from ordinary power series to Hahn series](evaluation-homomorphism.md)
- [The indeterminate evaluates to a Hahn series of positive order](image-of-the-indeterminate.md)
- [Hahn evaluation fixes constant series](image-of-a-scalar.md)
- [A coefficient of Hahn evaluation is a finite sum](coefficient-at-an-exponent.md)
- [Hahn evaluation preserves the coefficient at exponent zero](coefficient-at-zero.md)

## Related results

- [Formal summability of a family of Hahn series](https://github.com/facebookresearch/atlas-lean/blob/161e6b24fe3e74b636a9e962153019513a7edcb6/graph/roadmap/RingTheory/formal-power-series/hahn-series/summable-families-of-hahn-series/summable-family.md) gives the summability condition used here.
- [The formal sum from its coefficient slices](https://github.com/facebookresearch/atlas-lean/blob/161e6b24fe3e74b636a9e962153019513a7edcb6/graph/roadmap/RingTheory/formal-power-series/hahn-series/summable-families-of-hahn-series/formal-sum.md) describes how the sum is assembled.
- [Formal Laurent series](https://github.com/facebookresearch/atlas-lean/blob/50f5a611b6f9e4034bc8baf61219a0a4347c5a05/graph/roadmap/RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/bounded-below-coefficients.md) is the integer-exponent Laurent-series setting.

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), 9 December 2008, §3.1, p. 4, equation (2), for the coefficientwise sum; §3.4, p. 8, the construction preceding Corollary 16 and part (a), for substitution at infinitesimal arguments and its multiplicativity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the two branches of the evaluation family](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L49-L65) and [the Hahn evaluation map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L163-L167), including the convention outside positive order.
