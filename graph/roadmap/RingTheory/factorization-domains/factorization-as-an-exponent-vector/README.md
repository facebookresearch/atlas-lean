# Unique factorization as a finite exponent vector

Factorization data can be stored without choosing an order for the factors: choose representatives up to units, then count each representative. The resulting vector has finite support even when there are infinitely many possible factors. This separates three kinds of information: the support lists the distinct factors, the entries retain their repetitions, and neither records a unit multiplying the original element.

## What the vector records

- [The exponent vector of a factorization](exponent-vector.md)
- [The support consists of the distinct normalized factors](support-and-distinct-factors.md)

## Zero and the multiplicative identity

- [The exponent vector assigned to zero](vector-at-zero.md)
- [The identity has the zero exponent vector](vector-at-one.md)

## Calculating and comparing factorizations

- [Multiplication of nonzero elements adds their exponent vectors](product-adds-vectors.md)
- [A natural power scales the exponent vector](power-scales-vector.md)
- [Equal exponent vectors of nonzero elements determine associates](equality-up-to-a-unit.md)

## Related results

- [The set of distinct normalized prime factors](https://github.com/facebookresearch/atlas-lean/blob/fb7a431cf196f5bccb7f1e7b52d673aa40a9589b/graph/roadmap/RingTheory/factorization-domains/radicals-and-prime-factors-of-elements/distinct-normalized-primes.md)
- [Extended multiplicity of an element in a monoid](https://github.com/facebookresearch/atlas-lean/blob/ab95f1ceed263d4c96ada9b5292c545483700130/graph/roadmap/RingTheory/factorization-domains/multiplicity-of-divisors/extended-multiplicity.md)
- [Irreducible elements in a monoid](https://github.com/facebookresearch/atlas-lean/blob/ce6bccd806aa349a727ee247c9e3a3d1ddb29e74/graph/roadmap/Algebra/divisibility-and-gcd/irreducible-elements.md)

## Sources

- A. Geroldinger and Q. Zhong, [*Factorization theory in commutative monoids*](https://doi.org/10.1007/s00233-019-10079-0), *Semigroup Forum* **100** (2020), 22–51, §2.1, the displayed representation of an element of the free abelian monoid and the following definition of support.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (2.6), p. 8, for uniqueness up to units and order over a domain.
