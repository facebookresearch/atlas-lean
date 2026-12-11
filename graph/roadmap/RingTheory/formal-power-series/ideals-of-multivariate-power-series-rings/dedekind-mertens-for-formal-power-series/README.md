# Dedekind–Mertens for formal power series

The coefficients of a formal series generate an ideal in the base ring. For two series over a commutative Noetherian ring, the content of their product is related to the product of their contents by an exact equality after multiplication by an ideal power. A bound on polynomial degree is not needed: the exponent uses local generating sets of the second coefficient ideal.

## Coefficients and unit series

- [The coefficient content of a formal power series](coefficient-content.md)
- [Content estimates for the sum and product of two series](sum-and-product-estimates.md)
- [Multiplication by a series of unit content preserves content](unit-content-factor.md)
- [Finite expansions with shifted unit series](finite-unit-series-expansions.md)
- [Pseudodegree of a formal power series](pseudodegree.md)

## Local arguments and the product formula

- [A small change to a series preserves the content comparison](perturbing-a-series.md)
- [Recovering the ideal spanned by all but one local generator](deleting-a-local-generator.md)
- [The local generator count for series content](local-generator-bound.md)
- [The Dedekind–Mertens equality for formal power series](content-formula.md)
- [The product content gives a reduction in the coefficient ring](reduction-bound.md)

## Related results

- [The Dedekind–Mertens content formula](https://github.com/facebookresearch/atlas-lean/blob/683cb0605545be6abf54517c9defaa9b7e23c9c2/graph/roadmap/RingTheory/factorization-domains/dedekind-mertens-and-gaussian-polynomials/dedekind-mertens.md), for ordinary polynomials.
- [A coefficient test for extension of a finitely generated ideal](https://github.com/facebookresearch/atlas-lean/blob/44e170e9ea98ccd92780d584310dbab0dec6ec19/graph/roadmap/RingTheory/formal-power-series/ideals-of-multivariate-power-series-rings/finitely-generated-coefficient-test.md), for extension of an ideal from the coefficient ring, as opposed to multiplying two series contents.
- [Formal series inherit the absence of zero divisors](https://github.com/facebookresearch/atlas-lean/blob/64531a4ea497647326930248ffd1ad2fd52f63c2/graph/roadmap/RingTheory/formal-power-series/ideals-of-multivariate-power-series-rings/zero-divisors-in-formal-power-series-rings/absence-of-zero-divisors.md), for a different property of multiplication, under an assumption on zero divisors.

## Sources

- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://arxiv.org/pdf/1402.1100v2), arXiv:1402.1100v2 (8 October 2014), §1, pp. 1–2, and §2, Proposition 2.1 through Corollary 2.7, pp. 2–7. These are the scalar, one-variable results. Published in *Proceedings of the American Mathematical Society* 144 (2016), 917–924.
