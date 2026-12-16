# Additive Jordan decomposition of an endomorphism over a perfect field

Let $V$ be a [finite-dimensional vector space](../../bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) over a [perfect field](../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/perfect-field.md) $k$. For every endomorphism $\alpha$ of $V$, that is, every [linear map](../../../Algebra/modules/linear-map.md) $\alpha \colon V \to V$, there exist unique endomorphisms $\alpha_s$ and $\alpha_n$ of $V$ such that

1. $\alpha = \alpha_s + \alpha_n$,
2. $\alpha_s \circ \alpha_n = \alpha_n \circ \alpha_s$, and
3. $\alpha_s$ is semisimple, that is, every $\alpha_s$-invariant subspace of $V$ has an $\alpha_s$-invariant complement, and $\alpha_n$ is nilpotent, that is, $\alpha_n^m=0$ for some integer $m\ge 1$.

Moreover, each of $\alpha_s$ and $\alpha_n$ is a [polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) in $\alpha$ with coefficients in $k$.

## Depends on

- [Finite-dimensional vector space](../../bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Perfect field](../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Chinese remainder theorem for pairwise comaximal ideals](../../../RingTheory/commutative-rings/operations-on-ideals/chinese-remainder-theorem-for-rings.md)
- [Four equivalent characterizations of finite Galois extensions](../../../FieldTheory/galois-theory/galois-extension-characterization.md)
- [Eigenvalues of a linear map](../eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Characteristic polynomial of an operator](../characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Expansion

- Define the primary space of $\alpha$ for an [eigenvalue](../eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) $a$ as $V^a=\{v\in V : (\alpha-a)^m v=0 \text{ for some integer } m\ge 1\}$ (Milne, 2013, 1.21).
- Define $V$ to be the internal direct sum of subspaces $V_1,\ldots,V_r$ if every $v\in V$ can be written in exactly one way as $v=v_1+\cdots+v_r$ with $v_i\in V_i$ for each $i$ (used without proof in Milne, 2013, 1.21).
- Define a finite extension $L$ of a field $k$ to be Galois if $k$ is the set of elements of $L$ fixed by every automorphism of $L$ over $k$ (used without proof in Milne, 2013, proof of Proposition 1.22).
- Prove that if the [characteristic polynomial](../characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md) of $\alpha$ is a product of linear factors over $k$, then $V$ is the internal direct sum of the primary spaces of $\alpha$ (used without proof in Milne, 2013, 1.21, citing J. S. Milne, *Algebraic Groups*, 2017, X, 2.1).
- Prove that if the characteristic polynomial of $\alpha$ is a product of linear factors over $k$, then a decomposition of $\alpha$ satisfying conditions 1 to 3 is unique (used without proof in Milne, 2013, proof of Proposition 1.22).
- Prove that, for $k$ perfect, the characteristic polynomial of $\alpha$ is a product of linear factors over some finite Galois extension of $k$ (used without proof in Milne, 2013, proof of Proposition 1.22).

## Sources

- J. S. Milne, [*Lie Algebras, Algebraic Groups, and Lie Groups*](https://www.jmilne.org/math/CourseNotes/LAG.pdf), version 2.00 (2013), Chapter I, 1.21 and Proposition 1.22 with its proof, pp. 20–21.
