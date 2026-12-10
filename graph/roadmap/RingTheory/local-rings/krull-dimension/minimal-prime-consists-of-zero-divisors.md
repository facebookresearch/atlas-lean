# Every element of a minimal prime ideal is a zero divisor

Let $R$ be a commutative ring with identity and let $\mathfrak p$ be a minimal prime ideal of $R$, that is, a prime ideal of $R$ that contains no strictly smaller prime ideal. Then every element of $\mathfrak p$ is a zero divisor of $R$: for each $x \in \mathfrak p$ there is a nonzero $y \in R$ with $xy = 0$.

## Depends on

- [Ideal of a ring](../../commutative-rings/ideal.md)

## Proof depends on

- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../../commutative-rings/products-and-powers-of-ideals/radical-intersection-primes.md)

## Remarks

- Mathlib states this for commutative semirings, in the form that a minimal prime is disjoint from the set of non-zero-divisors: [Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MinimalPrime/Localization.lean#L91 "Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, author-hosted at https://web.mit.edu/18.705/www/13Ed.pdf, Section 14 (Krull–Cohen–Seidenberg Theory), Lemma (14.10) and its proof; Definition (2.1) for zero divisors and Exercise (3.18) for minimal primes.
