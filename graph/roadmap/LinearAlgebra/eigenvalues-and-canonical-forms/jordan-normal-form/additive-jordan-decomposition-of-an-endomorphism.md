# Additive Jordan decomposition of an endomorphism over a perfect field

Let $V$ be a [finite-dimensional vector space](../../bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) over a [perfect field](../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/perfect-field.md) $k$. For every endomorphism $\alpha$ of $V$, that is, every [linear map](../../../Algebra/modules/linear-map.md) $\alpha \colon V \to V$, there exist unique endomorphisms $\alpha_s$ and $\alpha_n$ of $V$ such that

1. $\alpha = \alpha_s + \alpha_n$,
2. $\alpha_s \circ \alpha_n = \alpha_n \circ \alpha_s$, and
3. $\alpha_s$ is semisimple and $\alpha_n$ is nilpotent.

Moreover, each of $\alpha_s$ and $\alpha_n$ is a [polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) in $\alpha$ with coefficients in $k$.

## Depends on

- [Finite-dimensional vector space](../../bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Perfect field](../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Chinese remainder theorem for pairwise comaximal ideals](../../../RingTheory/commutative-rings/operations-on-ideals/chinese-remainder-theorem-for-rings.md)
- [Four equivalent characterizations of finite Galois extensions](../../../FieldTheory/galois-theory/galois-extension-characterization.md)

## Expansion

1. Define semisimple endomorphisms of a finite-dimensional vector space (used without definition in Milne, Proposition 1.22).
2. Define nilpotent endomorphisms of a finite-dimensional vector space (used without definition in Milne, Proposition 1.22).
3. Define the primary space of $\alpha$ for an [eigenvalue](../eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) $a$ (Milne, 1.21).
4. Define internal direct sums of subspaces (used without definition in Milne, 1.21).
5. Define finite Galois extensions (used without definition in Milne, proof of Proposition 1.22).
6. Prove that if the [characteristic polynomial](../characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md) of $\alpha$ is a product of linear factors over $k$, then $V$ is the internal direct sum of the primary spaces of $\alpha$ (used without proof in Milne, 1.21).
7. Prove that if the characteristic polynomial of $\alpha$ is a product of linear factors over $k$, then a decomposition of $\alpha$ satisfying conditions 1 to 3 is unique (used without proof in Milne, proof of Proposition 1.22).
8. Prove that, for $k$ perfect, the characteristic polynomial of $\alpha$ is a product of linear factors over some finite Galois extension of $k$ (used without proof in Milne, proof of Proposition 1.22).
9. Prove that $\alpha_s$ and $\alpha_n$ are polynomials in $\alpha$ with coefficients in $k$ (not covered in Milne, proof of Proposition 1.22).

## Sources

- J. S. Milne, [*Lie Algebras, Algebraic Groups, and Lie Groups*](https://www.jmilne.org/math/CourseNotes/LAG.pdf), version 2.00 (2013), Chapter I, 1.21 and Proposition 1.22 with its proof, pp. 20–21.
