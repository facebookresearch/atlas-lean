# The product content gives a reduction in the coefficient ring

Let $f,g$ be univariate formal power series over a commutative Noetherian ring $R$. Set $I=c(f)c(g)$ and $J=c(fg)$. Then $J$ is a reduction of $I$: it is contained in $I$ and $I^{r+1}=JI^r$ for some $r\geq0$. For $g\ne0$, let $k$ be the local generator count for $c(g)$ used in the power-series content formula. The least such $r$ is at most $k-1$. This bounds the reduction number rather than asserting that $I$ and $J$ must be equal.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [The coefficient content of a formal power series](coefficient-content.md)
- [The local generator count for series content](local-generator-bound.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [Content estimates for the sum and product of two series](sum-and-product-estimates.md)
- [The Dedekind–Mertens equality for formal power series](content-formula.md)

## Expansion

Multiply the content formula by the $(k-1)$st power of the second content and regroup the ideal factors. Handle the zero ideal directly when the second series vanishes, without assigning a positive generator count to it.

## Related results

- [Product content is a reduction of the product of content ideals](https://github.com/facebookresearch/atlas-lean/blob/683cb0605545be6abf54517c9defaa9b7e23c9c2/graph/roadmap/RingTheory/factorization-domains/dedekind-mertens-and-gaussian-polynomials/reduction-bound.md), for the polynomial version with degree bounds.

## Sources

- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://arxiv.org/pdf/1402.1100v2), arXiv:1402.1100v2 (8 October 2014), §2, definition of reduction immediately before Corollary 2.7, and Corollary 2.7 with its proof, p. 7; the numerical exponent is the one defined for nonzero $g$ in Theorem 2.6. Published in *Proceedings of the American Mathematical Society* 144 (2016), 917–924.
