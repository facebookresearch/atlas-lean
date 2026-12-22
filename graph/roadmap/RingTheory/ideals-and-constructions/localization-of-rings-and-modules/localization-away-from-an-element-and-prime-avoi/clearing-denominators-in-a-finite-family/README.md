# Clearing denominators in a finite family

Let $R$ and $S$ be commutative semirings with identity, let $M$ be a multiplicative submonoid of $R$, and let the structure map $\ell:R\to S$ exhibit $S$ as the localization of $R$ at $M$. For any function $x:J\to S$ and any finite set $F\subseteq J$ there is a single $d\in M$ such that, for every $i\in F$, the product $\ell(d)x(i)$ belongs to the image $\ell(R)$ of the base semiring.

## Idea

Each element of a localization has some denominator, and one denominator for a finite collection is obtained by multiplying the individual ones. Once that element is fixed, the scaled values [come from the base semiring](../../elements-coming-from-the-base-of-a-semiring-alge/elements-coming-from-the-base-of-a-semiring-alge.md). Their preimages need not be unique, but distinct values still have distinct chosen numerators. Neither a domain nor an embedding of the base is part of the setup. Finiteness matters: in $\mathbb Z[1/2]$ every finite subfamily of $(2^{-n})_{n\ge0}$ is cleared by a power of $2$, but no single power of $2$ clears the whole family.

## Statements

- [One denominator clears a selected finite family](one-denominator-for-many-values.md)
- [The image of a chosen numerator](the-numerator-equation.md)
- [An injective family has distinct chosen numerators](distinct-values-distinct-numerators.md)
- [The image of the numerator set is the scaled set of values](image-of-the-numerator-set.md)
- [Clearing denominators preserves the size of a finite set](number-of-numerators.md)

## Related results

- [Divisibility by a polynomial denominator](../../../../../Algebra/polynomials/denominators-of-rational-polynomials/polynomial-denominator-dvd-iff.md)
- [An algebra denominator as a generator of a scalar ideal](../../../../integral-extensions/denominators-of-algebraic-elements/clearing-ideal-generator.md)
- [Classes of fractions with numerator and denominator in one component](../homogeneous-localization/equal-degree-fractions.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (11.1), p. 66, for the localization map and the invertibility of images of denominators in the commutative-ring case.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 6.7, p. 27, for a common denominator of a finite collection in a fraction field.
