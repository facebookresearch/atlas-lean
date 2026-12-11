# Universal splitting algebras of monic polynomials

A monic polynomial over a commutative ring need not split over that ring. Its splitting algebra supplies a labeled complete factorization that can be sent to any specified ordered complete factorization in another algebra. It can be built either by imposing the symmetric coefficient equations on all the roots at once or by adjoining one root of the residual polynomial at a time. The second description gives an explicit free module basis.

## The complete ordered factorization

- [The coefficient presentation of the splitting algebra](presentation.md)
- [The universal roots give a complete factorization](universal-factorization.md)
- [Maps out of the splitting algebra classify complete ordered factorizations](ordered-factorizations.md)
- [Complete factorizations over a ring need not be unique](nonunique-factorizations.md)
- [Uniqueness with the universal roots fixed in order](uniqueness.md)
- [Reordering the universal roots gives algebra automorphisms](permuting-universal-roots.md)

## Adjoining the roots one at a time

- [The splitting algebra by successive adjunction of roots](successive-adjunction.md)
- [Splitting the residual polynomial after the last labeled root](residual-splitting-algebra.md)
- [A free basis of bounded monomials in the universal roots](bounded-exponent-basis.md)

## Changing coefficients

- [Splitting algebras commute with extending the coefficient ring](change-of-scalars.md)

## Related results

For the two-factor problem with prescribed monic degrees, see [Maps from the universal ring classify ordered factorizations](https://github.com/facebookresearch/atlas-lean/blob/f5861ab4cc2345418a431bf9987f1606c836ef60/graph/roadmap/RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/universal-factorization-rings/maps-and-factorizations.md). For the coefficient identities, see [Elementary symmetric polynomials](https://github.com/facebookresearch/atlas-lean/blob/31dd9b38c2029fb9976be554446236d521f6ce95/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/elementary-polynomials.md) and [Viète’s formulas for a product of linear factors](https://github.com/facebookresearch/atlas-lean/blob/31dd9b38c2029fb9976be554446236d521f6ce95/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/vieta.md). For the distinct field-extension problem, see [Splitting fields are unique up to base-field isomorphism](https://github.com/facebookresearch/atlas-lean/blob/d56afed6ea4616d3caed3a19d61a23af82b51d0c/graph/roadmap/FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/uniqueness-of-splitting-fields.md).

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), J. Algebra Appl. 4 (2005), 59–75; arXiv:math/0211125v1, §1.1–1.10, pp. 3–5, for the coefficient presentation, universal property, root-adjunction tower, scalar extension and free basis.
