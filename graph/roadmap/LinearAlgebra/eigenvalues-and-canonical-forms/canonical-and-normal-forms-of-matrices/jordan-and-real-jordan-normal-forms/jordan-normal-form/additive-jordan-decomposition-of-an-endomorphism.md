# Additive Jordan decomposition of an endomorphism over a perfect field

Let $V$ be a [finite-dimensional vector space](../../../../bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) over a [perfect field](../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md) $k$. Given a [linear map](../../../../../Algebra/modules/linear-map.md) $\alpha \colon V \to V$, exactly one ordered pair $(\alpha_s,\alpha_n)$ of linear maps $V\to V$ satisfies the following three conditions:

1. $\alpha = \alpha_s + \alpha_n$,
2. $\alpha_s \circ \alpha_n = \alpha_n \circ \alpha_s$, and
3. $\alpha_s$ is semisimple, that is, every $\alpha_s$-invariant subspace of $V$ has an $\alpha_s$-invariant complement, and $\alpha_n$ is nilpotent, that is, $\alpha_n^m=0$ for some integer $m\ge 1$.

There are [polynomials](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) $P,Q\in k[X]$ with $P(\alpha)=\alpha_s$ and $Q(\alpha)=\alpha_n$.

## Depends on

- [Finite-dimensional vector space](../../../../bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Perfect field](../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Polynomial nilpotent and semisimple parts](../../existence-of-a-jordan-chevalley-decomposition/polynomial-nilpotent-and-semisimple-parts.md): existence, with both parts polynomials in $\alpha$
- [Chinese remainder theorem for pairwise comaximal ideals](../../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md)
- [Four equivalent characterizations of finite Galois extensions](../../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md)
- [Eigenvalues of a linear map](../../../eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Characteristic polynomial of an operator](../../../characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Expansion

- Define the primary space of $\alpha$ for an [eigenvalue](../../../eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) $a$ as $V^a=\{v\in V : (\alpha-a)^m v=0 \text{ for some integer } m\ge 1\}$ (Milne, 2013, 1.21).
- Define $V$ to be the internal direct sum of subspaces $V_1,\ldots,V_r$ if every $v\in V$ can be written in exactly one way as $v=v_1+\cdots+v_r$ with $v_i\in V_i$ for each $i$ (used without proof in Milne, 2013, 1.21).
- Define a finite extension $L$ of a field $k$ to be Galois if $k$ is the set of elements of $L$ fixed by every automorphism of $L$ over $k$ (used without proof in Milne, 2013, proof of Proposition 1.22).
- Prove that if the [characteristic polynomial](../../../characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md) of $\alpha$ is a product of linear factors over $k$, then $V$ is the internal direct sum of the primary spaces of $\alpha$ (used without proof in Milne, 2013, 1.21, citing J. S. Milne, *Algebraic Groups*, 2017, X, 2.1).
- Prove that if the characteristic polynomial of $\alpha$ is a product of linear factors over $k$, then a decomposition of $\alpha$ satisfying conditions 1 to 3 is unique (used without proof in Milne, 2013, proof of Proposition 1.22).
- Prove that, for $k$ perfect, the characteristic polynomial of $\alpha$ is a product of linear factors over some finite Galois extension of $k$ (used without proof in Milne, 2013, proof of Proposition 1.22).

## Sources

- J. S. Milne, [*Lie Algebras, Algebraic Groups, and Lie Groups*](https://www.jmilne.org/math/CourseNotes/LAG.pdf), version 2.00 (2013), Chapter I, 1.21 and Proposition 1.22 with its proof, pp. 20–21.
