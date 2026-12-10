# Reduction modulo a prime as a test for irreducibility over the rationals

Let $f = a_n T^n + a_{n-1} T^{n-1} + \dots + a_0 \in \mathbb{Z}[T]$ be primitive, that is, $\gcd(a_0, a_1, \dots, a_n) = 1$. Suppose that there is a prime number $p$ that does not divide the leading coefficient of $f$ and such that the reduction $\bar f = \bar a_n T^n + \dots + \bar a_0$ of $f$ modulo $p$, obtained by replacing each coefficient by its class in $\mathbb{Z}/p\mathbb{Z}$, is irreducible in $(\mathbb{Z}/p\mathbb{Z})[T]$. Then $f$ is irreducible in $\mathbb{Q}[T]$.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Proof depends on

- [Gauss's lemma: a factorization over the field of fractions gives one over the ring](gauss-lemma-factorization.md)

## Remarks

The source's claims beyond the statement above. Conrad (Theorem 3.1, p. 3) first proves the monic case: "If $f(T) \in \mathbb{Z}[T]$ is monic and there is a prime $p$ such that $\overline{f}(T)$ is irreducible in $(\mathbb{Z}/p\mathbb{Z})[T]$ then $f(T)$ is irreducible in $\mathbb{Q}[T]$." In Remark 1.4 (p. 1) he writes: "There are monic polynomials in $\mathbb{Z}[T]$ that are irreducible in $\mathbb{Q}[T]$ but are reducible mod $p$ for all $p$, e.g., $T^4 - 10T^2 + 1$. So the reduction mod $p$ test does not always apply."

## Sources

- Keith Conrad, *Irreducibility tests in Q[T]*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/irredtestsoverQ.pdf (PDF dated 17 January 2020 in its metadata, read 10 December 2026), Appendix A (Relaxing the monicity condition), Theorem A.3, p. 7, with primitivity as in Definition A.1, p. 6.
