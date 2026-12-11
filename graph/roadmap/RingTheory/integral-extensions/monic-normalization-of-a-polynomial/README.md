# Monic normalization of a polynomial

A polynomial with an invertible leading coefficient can be made monic by division. The construction here instead changes the polynomial so that a root is scaled by the leading coefficient. It therefore makes sense without inverting that coefficient. It is an operation on a chosen polynomial, not the integral closure of a ring or a preferred denominator for an algebraic element.

## The construction and its coefficients

- [Monic normalization by the leading coefficient](coefficient-construction.md)
- [Integral normalization preserves the degree](degree.md)
- [Integral normalization of a nonzero polynomial is monic](monicity.md)
- [Normalization introduces no new coefficient positions](support.md)

## Scaling, evaluation and change of coefficients

- [Multiplying the normalization by its original leading coefficient](relation-to-root-scaling.md)
- [Evaluating the normalized polynomial at a scaled argument](evaluation.md)
- [Transferring a root to the normalized polynomial](transferring-a-root.md)
- [Monic normalization under a coefficient map](coefficient-maps.md)

## Related results

- [Scaling a polynomial through its coefficients](https://github.com/facebookresearch/atlas-lean/blob/42d3a83a03ea5ab76f2c75c201d9e9361fb96505/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/coefficient-transformation.md)
- [Evaluating a scaled polynomial at a scaled argument](https://github.com/facebookresearch/atlas-lean/blob/42d3a83a03ea5ab76f2c75c201d9e9361fb96505/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/evaluation.md)
- [Multiplication by a nonzero scalar makes an algebraic element integral](https://github.com/facebookresearch/atlas-lean/blob/dd254c0d3607bb3cfe60f85d9a602c6a5ae8920f/graph/roadmap/RingTheory/integral-extensions/integral-closure-and-integrally-closed-rings/integral-multiple-of-an-algebraic-element.md)

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 6.7, p. 27, the rescaled monic equation over a domain and its fraction field.
