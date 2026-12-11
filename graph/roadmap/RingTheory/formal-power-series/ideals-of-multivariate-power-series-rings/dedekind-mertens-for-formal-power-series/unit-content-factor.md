# Multiplication by a series of unit content preserves content

Let $R$ be commutative and Noetherian. If the coefficients of $f\in R[[X]]$ generate the entire ring $R$, then

$$c(fg)=c(g)\qquad\text{for every }g\in R[[X]].$$

The hypothesis is $c(f)=R$; it does not require $f$ to have a multiplicative inverse.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [The coefficient content of a formal power series](coefficient-content.md)

## Proof depends on

- [Content estimates for the sum and product of two series](sum-and-product-estimates.md)
- [Lasker–Noether theorem: primary decomposition in a Noetherian module](../../../noetherian-and-artinian-rings/lasker-noether-theorem.md)
- [Radical of an ideal](../../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Expansion

Decompose the product content into primary ideals. For each component the proof needs its extension to the series ring to remain primary, the corresponding radical test, and coefficientwise membership in the extended ideal. These power-series steps do not follow from primary decomposition alone.

## Related results

- [A coefficient test for extension of a finitely generated ideal](https://github.com/facebookresearch/atlas-lean/blob/44e170e9ea98ccd92780d584310dbab0dec6ec19/graph/roadmap/RingTheory/formal-power-series/ideals-of-multivariate-power-series-rings/finitely-generated-coefficient-test.md), for membership in the extended ideal; it does not say that primary ideals stay primary.
- [Formal series inherit the absence of zero divisors](https://github.com/facebookresearch/atlas-lean/blob/64531a4ea497647326930248ffd1ad2fd52f63c2/graph/roadmap/RingTheory/formal-power-series/ideals-of-multivariate-power-series-rings/zero-divisors-in-formal-power-series-rings/absence-of-zero-divisors.md), which instead assumes no zero divisors in the coefficient ring.

## Sources

- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://arxiv.org/pdf/1402.1100v2), arXiv:1402.1100v2 (8 October 2014), §2, Proposition 2.1 and its primary-decomposition proof, p. 2. Only the Noetherian statement proved there is used. Published in *Proceedings of the American Mathematical Society* 144 (2016), 917–924.
