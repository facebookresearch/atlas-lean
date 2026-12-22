# Clearing denominators in a finite family

Let $R$ and $S$ be commutative semirings with identity, let $M$ be a multiplicative submonoid of $R$, and let the structure map $\ell:R\to S$ exhibit $S$ as the localization of $R$ at $M$. For any function $x:J\to S$ and any finite set $F\subseteq J$ there is a single $d\in M$ such that, for every $i\in F$, the product $\ell(d)x(i)$ belongs to the image $\ell(R)$ of the base semiring.

## Idea

Each element of a localization has some denominator, and one denominator for a finite collection is obtained by multiplying the individual ones. Once that element is fixed, the scaled values come from the base semiring. Their preimages need not be unique, but distinct values still have distinct chosen numerators. Neither a domain nor an embedding of the base is part of the setup. Finiteness matters: in $\mathbb Z[1/2]$ every finite subfamily of $(2^{-n})_{n\ge0}$ is cleared by a power of $2$, but no single power of $2$ clears the whole family.

## Statements

- [One denominator clears a selected finite family](one-denominator-for-many-values.md)
- [Belonging to the image of the base semiring](belonging-to-the-base-image.md)
- [The image of a chosen numerator](the-numerator-equation.md)
- [An injective family has distinct chosen numerators](distinct-values-distinct-numerators.md)
- [The image of the numerator set is the scaled set of values](image-of-the-numerator-set.md)
- [Clearing denominators preserves the size of a finite set](number-of-numerators.md)

## Related results

- [Divisibility by a polynomial denominator](../../../../../Algebra/polynomials/denominators-of-rational-polynomials/polynomial-denominator-dvd-iff.md)
- [An algebra denominator as a generator of a scalar ideal](https://github.com/facebookresearch/atlas-lean/blob/2d0978bae9e4dd75c4038f9fe575d0864a569a02/graph/roadmap/RingTheory/integral-extensions/denominators-of-algebraic-elements/clearing-ideal-generator.md) (proposed in an open pull request, not yet merged)
- [Every sufficiently large power clears a homogeneous denominator](https://github.com/facebookresearch/atlas-lean/blob/66fa696fa03f463884e6e7a6e664fb0be04ababd/graph/roadmap/RingTheory/ideals-and-constructions/localization-away-from-an-element-and-prime-avoi/homogeneous-localization/clearing-denominators.md) (proposed in an open pull request, not yet merged)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (11.1), p. 66, for the localization map and the invertibility of images of denominators in the commutative-ring case.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 6.7, p. 27, for a common denominator of a finite collection in a fraction field.
