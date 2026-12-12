# Adding exponents multiplies powers of a principal Hahn unit

Let $G$ be a linearly ordered additive commutative monoid in which translation preserves and reflects order and $R$ a commutative binomial ring with identity. If $x$ is a unit of the Hahn series ring over $R$ on $G$ with $x-1$ of positive order, then for all $r,s\in R$ its binomial powers satisfy

$$x^{r+s}=x^r x^s.$$

Both sides are principal units: order is the least support exponent and is $+\infty$ for the zero series. The base $x$ is fixed on both sides; this is an addition law for exponents.

## Related results

- [Vandermonde’s identity for commuting binomial arguments](https://github.com/facebookresearch/atlas-lean/blob/671d2a87932e902d49d399a99905116451732395/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/binomial-rings-and-integer-valued-polynomials/vandermonde-for-commuting-elements.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.pow_add](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Binomial.lean#L106 "HahnSeries.pow_add").
