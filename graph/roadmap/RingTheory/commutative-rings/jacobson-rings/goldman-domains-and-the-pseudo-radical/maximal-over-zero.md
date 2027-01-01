# Detecting Goldman domains by maximal ideals of a polynomial ring

Let $D$ be a commutative integral domain and $X$ an indeterminate. The following conditions are equivalent:

1. $P^*(D)\ne(0)$.
2. There is a degree-one polynomial $g\in D[X]$ such that $(g)$ is a maximal ideal of $D[X]$ and contains no strictly smaller nonzero prime ideal.
3. Some maximal ideal of $D[X]$ is minimal under inclusion among the nonzero prime ideals of $D[X]$.
4. There is a maximal ideal $M$ of $D[X]$ with $M\cap D=(0)$.

In the two minimality conditions, the zero prime is not a competitor.

## Depends on

- [Prime ideal of a commutative ring](../../ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](../../ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Ideal of a ring](../../ideals-and-ideal-operations/ideal.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Pseudo-radical of a commutative ring](pseudo-radical.md)

## Proof depends on

- [Extension and contraction of ideals along a ring homomorphism](../../ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)
- [A single denominator generates the fraction field of a Goldman domain](one-denominator.md)
- [Contraction of the pseudo-radical under an integral extension of domains](integral-contraction.md)
- [Quotient ring of a commutative ring by an ideal](../../ideals-and-ideal-operations/quotient-ring.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../ideals-and-ideal-operations/maximal-ideal-field.md)
- [The polynomial quotient adjoining an inverse](polynomial-quotient-adjoining-an-inverse.md)
- [Primes strictly below the inverse-relation ideal are zero](primes-below-the-inverse-relation-ideal.md)
- [Scaling a ring generator of a field to an integral element](scaling-a-ring-generator-to-an-integral-element.md)

## Expansion


The inverse-relation quotient identifies the quotient by $(sX-1)$ with $D[1/s]$, and the prime-ideal lemma rules out strictly smaller nonzero primes. For the reverse implication, scaling the residue of $X$ gives an integral intermediate domain whose fraction field is the given residue field. The remaining step is to show that for the contracted prime $P=M\cap D$, the ideal $P[X]$ is prime but not maximal in $D[X]$, so it is strictly below $M$ and minimality among nonzero primes forces $P[X]=(0)$.

## Sources

- Robert W. Gilmer, Jr., [*The pseudo-radical of a commutative ring*](https://msp.org/pjm/1966/19-2/pjm-v19-n2-p10-s.pdf), Pacific Journal of Mathematics **19**, no. 2 (1966), 275–284, §3, Theorem 3 and proof, pp. 280–281. In the proof of (a) to (b), every prime strictly below the constructed principal prime is shown to be zero.
