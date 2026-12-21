# Splitting algebras commute with extending the coefficient ring

Let $A$ be a commutative ring with identity and $f\in A[T]$ a monic polynomial of degree $n\geq1$. Write $S$ for its splitting algebra and $\tau_1,\ldots,\tau_n$ for the ordered universal roots. Let $\phi:A\to B$ be a homomorphism of commutative rings with identity. Write $S_B$ for the splitting algebra of the coefficientwise image $\phi(f)$ over $B$ and $\tau'_1,\ldots,\tau'_n$ for its universal roots. The canonical comparison is a $B$-algebra isomorphism

$$B\otimes_A S\ \longrightarrow\ S_B,\qquad 1\otimes\tau_i\longmapsto\tau'_i.$$

It extends the map $S\to S_B$ given by the ordered universal factorization over $S_B$. No flatness of $B$ over $A$ is assumed.

## Depends on

- [Maps out of the splitting algebra classify complete ordered factorizations](splitting-algebra-maps-and-ordered-roots.md)
- [Extend Scalars](../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/tensor-scalar-extension-of-commutative-algebras/extend-scalars.md)
- [Extend Scalars Unit](../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/tensor-scalar-extension-of-commutative-algebras/extend-scalars-unit.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- [Maps out of the splitting algebra classify complete ordered factorizations](splitting-algebra-maps-and-ordered-roots.md)
- [Uniqueness with the universal roots fixed in order](uniqueness.md)
- [Extend Scalars](../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/tensor-scalar-extension-of-commutative-algebras/extend-scalars.md)
- [Extend Scalars Unit](../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/tensor-scalar-extension-of-commutative-algebras/extend-scalars-unit.md)

## Expansion

The missing input is the mapping property of scalar extension for commutative algebras, applied to the universal factorization with coefficients transported to the new base.

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), J. Algebra Appl. 4 (2005), 59–75; arXiv:math/0211125v1, §1.9, p. 5, for the base-change isomorphism induced by the splitting of the coefficientwise image.
