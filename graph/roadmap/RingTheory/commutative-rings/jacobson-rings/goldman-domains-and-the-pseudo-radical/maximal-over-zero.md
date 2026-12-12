# Detecting Goldman domains by maximal ideals of a polynomial ring

Let $D$ be a commutative integral domain and $X$ an indeterminate. The following conditions are equivalent:

1. $P^*(D)\ne(0)$.
2. There is a degree-one polynomial $g\in D[X]$ such that $(g)$ is a maximal ideal of $D[X]$ and contains no strictly smaller nonzero prime ideal.
3. Some maximal ideal of $D[X]$ is minimal under inclusion among the nonzero prime ideals of $D[X]$.
4. There is a maximal ideal $M$ of $D[X]$ with $M\cap D=(0)$.

In the two minimality conditions, the zero prime is not a competitor.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Ideal of a ring](../../ideal.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Pseudo-radical of a commutative ring](pseudo-radical.md)

## Proof depends on

- [A single denominator generates the fraction field of a Goldman domain](one-denominator.md)
- [Contraction of the pseudo-radical under an integral extension of domains](integral-contraction.md)
- [Quotient ring of a commutative ring by an ideal](../../quotient-ring.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../maximal-ideal-field.md)

## Expansion

The proof uses the quotient by $sX-1$, extension and contraction of polynomial ideals, and the passage from an algebraic generator to a nonzero multiple integral over the base.

## Related results

- [Prime ideal of a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
- [Extension and contraction of ideals along a ring homomorphism](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)

## Sources

- Robert W. Gilmer, Jr., [*The pseudo-radical of a commutative ring*](https://msp.org/pjm/1966/19-2/pjm-v19-n2-p10-s.pdf), Pacific Journal of Mathematics **19**, no. 2 (1966), 275–284, §3, Theorem 3 and proof, pp. 280–281. In the proof of (a) to (b), every prime strictly below the constructed principal prime is shown to be zero.
