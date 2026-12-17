# The determinant trick for a chosen family of generators

Let $m_1,\ldots,m_n$ generate a module $M$ over a commutative ring $A$ with identity.
For an $A$-linear endomorphism $u$ of $M$, choose coefficients $b_{ij}\in A$ satisfying

$$
u(m_i)=\sum_{j=1}^n b_{ij}m_j \qquad(1\leq i\leq n).
$$

Let $B=(b_{ij})$ and let $p_B(T)=\det(TI_n-B)\in A[T]$, where $I_n$ is the identity
matrix of size $n$. Then $p_B(u)$ is the zero
endomorphism of $M$. The family need not be a basis: the assertion applies to each matrix
of coefficients satisfying the displayed identities.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finitely generated module](../finitely-generated-module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)
- [Exists finite Free cover](../../../Algebra/categories-of-algebraic-structures/modules/homological-algebra-of-modules/projective-resolutions-of-finitely-generated-mod/exists-finite-free-cover.md)

## Expansion

The missing step is descent of polynomial evaluation along the surjection sending the standard basis to the chosen generators (Altman–Kleiman, §10.1, immediately before Theorem 10.2).

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 2013 edition, §10.1 and Theorem 10.2, p. 60.
