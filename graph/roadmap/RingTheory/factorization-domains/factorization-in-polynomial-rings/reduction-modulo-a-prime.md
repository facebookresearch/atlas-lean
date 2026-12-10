# Reduction modulo a prime as a test for irreducibility over the rationals

Let $f = a_n T^n + a_{n-1} T^{n-1} + \dots + a_0 \in \mathbb{Z}[T]$ be primitive, that is, $\gcd(a_0, a_1, \dots, a_n) = 1$. Suppose that there is a prime number $p$ that does not divide the leading coefficient of $f$ and such that the reduction $\bar f = \bar a_n T^n + \dots + \bar a_0$ of $f$ modulo $p$, obtained by replacing each coefficient by its class in $\mathbb{Z}/p\mathbb{Z}$, is irreducible in $(\mathbb{Z}/p\mathbb{Z})[T]$. Then $f$ is irreducible in $\mathbb{Q}[T]$.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Primitive polynomial over a unique factorization domain](primitive-polynomial.md)
- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)

## Proof depends on

- [Gauss's lemma: a factorization over the field of fractions gives one over the ring](gauss-lemma-factorization.md)

## Sources

- Keith Conrad, *Irreducibility tests in Q[T]*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/irredtestsoverQ.pdf (PDF dated 17 January 2020 in its metadata, read 10 December 2026), Appendix A (Relaxing the monicity condition), Theorem A.3, p. 7, with primitivity as in Definition A.1, p. 6.
