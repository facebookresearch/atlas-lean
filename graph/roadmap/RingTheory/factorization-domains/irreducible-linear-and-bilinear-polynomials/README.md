# Irreducible linear and bilinear polynomials

A polynomial can have high total degree and still be linear in one variable. The first test below uses that variable to constrain a factorization; the second uses total degree one instead. In both tests it matters what is allowed to divide the coefficients. For sums of monomials there is a different way to see the linear variable: look for a variable that occurs to exponent one in a single term and is absent from the other terms. The paired-variable forms below are a family for which the variable sets are disjoint term by term.

## Two linearity tests

- [An irreducibility test for a polynomial linear in one variable](linear-in-one-variable.md)
- [A primitive polynomial of total degree one is irreducible](total-degree-one.md)

## Homogeneous linear forms

- [The linear form attached to a coefficient family](linear-form-from-coefficients.md)
- [Irreducibility of a homogeneous linear form](irreducible-linear-forms.md)

## Disjoint supports and bilinear forms

- [Irreducibility from disjoint variable sets of monomials](separate-variable-supports.md)
- [The polynomial formed from paired variables](paired-variable-polynomial.md)
- [Irreducibility of a sum of paired-variable products](irreducible-paired-variable-forms.md)

## Related results

- [Irreducible elements in a monoid](https://github.com/facebookresearch/atlas-lean/blob/ce6bccd806aa349a727ee247c9e3a3d1ddb29e74/graph/roadmap/Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Multivariate polynomials over a commutative semiring](https://github.com/facebookresearch/atlas-lean/blob/af8911a76d44985706269e61c88ed8acae3cb2b1/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Primitive polynomial](https://github.com/facebookresearch/atlas-lean/blob/538731db6bf8b2036d7a0d04495bd46a65577e66/graph/roadmap/RingTheory/factorization-domains/factorization-in-polynomial-rings/primitive-polynomial.md)

## Sources

- [*Factorization in Polynomial Rings*](https://www.math.columbia.edu/~khovanov/MA2_2022/files/05_polyfactor.pdf), Columbia course notes, PDF of 13 February 2019, Example 2.10, p. 8, for degree one in a polynomial ring in one variable over a field.
- The example $xy-zw$ over the complex numbers is posed as an exercise in the [University of Michigan determinant handout](https://public.websites.umich.edu/~brgould/det.pdf), PDF of 17 February 2018, opening problem and its solution, p. 1.
