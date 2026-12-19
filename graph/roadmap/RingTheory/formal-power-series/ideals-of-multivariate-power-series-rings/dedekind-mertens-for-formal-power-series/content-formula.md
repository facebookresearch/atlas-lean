# The Dedekind–Mertens equality for formal power series

Let $R$ be a commutative Noetherian ring, and fix $0\ne g\in R[[X]]$. Take $k$ to be the maximum, over maximal ideals $\mathfrak m$ of $R$, of the minimum number of generators of $c(g)R_{\mathfrak m}$ over $R_{\mathfrak m}$. For every $f\in R[[X]]$,

$$c(f)^{k-1}c(fg)=c(f)^k c(g).$$

The powers are ideal powers in $R$; the zeroth power is $R$. The exponent is governed by the content of the second series even though the powers are taken on the content of the first.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [The coefficient content of a formal power series](coefficient-content.md)
- [The local generator count for series content](local-generator-bound.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [An ideal is the intersection of its contracted localizations at maximal ideals](../../../ideals-and-constructions/localization-of-ideals-and-submodules/eq-i-inf-comap-map-localization-maximal.md)
- [Content estimates for the sum and product of two series](sum-and-product-estimates.md)
- [Multiplication by a series of unit content preserves content](content-preserved-by-a-unit-content-series.md)
- [Finite expansions with shifted unit series](finite-unit-series-expansions.md)
- [Pseudodegree of a formal power series](pseudodegree.md)
- [A small change to a series preserves the content comparison](perturbing-a-series.md)
- [Recovering the ideal spanned by all but one local generator](deleting-a-local-generator.md)

## Expansion

After localizing the coefficient ideals, induct on the number of generators of the second content. Separate a unit-series term whose scalar is a minimal generator, and use the local generator lemma on the remainder. The inner induction lowers the pseudodegree of the first series. Formalization needs coefficient transport to the local coefficient ring and the two product-content inclusions in Claims 1 and 2 on p. 6; it should not identify the localization of an arbitrary series ring with all series over the localized ring.

## Related results

- [The Dedekind–Mertens content formula](../../../factorization-domains/dedekind-mertens-and-gaussian-polynomials/dedekind-mertens.md), for polynomials and a degree bound instead of the local generator count.

## Sources

- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://arxiv.org/pdf/1402.1100v2), arXiv:1402.1100v2 (8 October 2014), §2, Theorem 2.6, p. 5, with the double induction and the two estimates on pp. 5–7. The [arXiv listing](https://arxiv.org/abs/1402.1100) records acceptance for *Proceedings of the American Mathematical Society* in the comments to the 8 October 2014 version (listing read 19 December 2026).
- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://doi.org/10.1090/proc/12661), *Proceedings of the American Mathematical Society* 144 (2016), 917–924 (not read; unverified).
