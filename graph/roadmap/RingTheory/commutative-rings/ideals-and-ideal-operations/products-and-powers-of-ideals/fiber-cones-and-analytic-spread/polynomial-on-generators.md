# Polynomiality when the number of algebra generators equals the Krull dimension

Let $k$ be a field and $A$ a commutative $k$-algebra with identity. Suppose that $A$ has Krull dimension $n$, where $n$ is a nonnegative integer, and that $a_1,\ldots,a_n$ generate $A$ as a $k$-algebra. Then the evaluation map

$$
k[X_1,\ldots,X_n]\longrightarrow A,\qquad X_i\longmapsto a_i
$$

is a $k$-algebra isomorphism. No domain hypothesis on $A$ is needed. For $n=0$ the map is the structure map $k\to A$.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Finitely generated algebra](../../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Krull dimension of a commutative semiring](../../../../local-rings/krull-dimension/krull-dimension.md)
- [Multivariate polynomials over a commutative semiring](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

- [The image of multivariate polynomial evaluation](../../../../cluster-algebras/upper-and-lower-bounds-for-acyclic-cluster-algeb/image-of-polynomial-evaluation.md)
- [A polynomial ring in n variables over a field has dimension n](../../../../local-rings/krull-dimension/dimension-of-polynomial-ring-over-field.md)
- [Products of nonzero multivariate polynomials over a semiring without zero divisors](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/no-zero-divisors-in-polynomial-rings.md)
- [The preimage of a prime ideal under a ring homomorphism is prime](../../prime-ideals-and-radicals/preimage-of-prime-ideal.md)

## Expansion

Isolate the comparison of prime chains for a surjection from a domain of finite Krull dimension onto a ring of the same dimension. The map to test for injectivity is evaluation at the specified generators.

## Sources

- The isomorphism on the given generators is derived here. Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, supplies the definitions of [Krull dimension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Basic.lean#L29 "ringKrullDim"), [the generated subalgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Subalgebra/Lattice.lean#L35 "Algebra.adjoin") and [polynomial evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L571 "MvPolynomial.aeval").
