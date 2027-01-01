# Standard monomials are a basis of the quotient by an ideal

Let $k$ be a field, fix a [monomial order](monomial-order.md) on the monomials of $S=k[x_i:i\in\sigma]$, and let $I$ be an ideal of $S$. A monomial is **standard** for $I$ if it is not in the [initial ideal](../initial-ideals-of-determinantal-ideals/initial-ideal.md) of $I$, that is, if no leading monomial of a nonzero element of $I$ divides it. Then:

1. The classes of the standard monomials form a basis of the $k$-vector space $S/I$: they are linearly independent, as a family indexed by the standard monomials, and they span $S/I$. In particular different standard monomials have different classes. Equivalently, for every $f\in S$ there is exactly one linear combination $\operatorname{NF}(f)$ of standard monomials with $f-\operatorname{NF}(f)\in I$.
2. If $G$ is a [Gröbner basis](is-groebner-basis.md) of $I$, then $\operatorname{NF}(f)$ is the remainder of every division of $f$ by $G$, in the sense of the [division algorithm](division-algorithm.md).

The polynomial $\operatorname{NF}(f)$ is the **normal form** of $f$ modulo $I$. The map $\operatorname{NF}$ is $k$-linear with kernel $I$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md)
- [Monomial order](monomial-order.md)
- [Initial ideal for a monomial order](../initial-ideals-of-determinantal-ideals/initial-ideal.md)
- [Gröbner basis](is-groebner-basis.md)
- [Division algorithm for multivariate polynomials](division-algorithm.md)

## Proof depends on

- [Division algorithm for multivariate polynomials](division-algorithm.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
