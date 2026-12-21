# Descent of polynomial evaluation along a finite free cover

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), $M$ an $R$-[module](../../../Algebra/modules/module.md), $n$ a nonnegative integer, and $m_1,\ldots,m_n$ elements of $M$. Let $e_1,\ldots,e_n$ be the standard basis of the [free module](../../../LinearAlgebra/bases-and-dimension/free-module.md) $R^n$ and $\alpha\colon R^n\to M$ the [$R$-linear map](../../../Algebra/modules/linear-map.md) with $\alpha(e_i)=m_i$ for $1\leq i\leq n$, assumed [surjective](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md). Let $\varphi\colon M\to M$ and $\Phi\colon R^n\to R^n$ be $R$-linear endomorphisms satisfying $\varphi\alpha=\alpha\Phi$. Then for every [polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) $p(T)\in R[T]$, $p(\varphi)\alpha=\alpha p(\Phi)$ as maps $R^n\to M$.

## Depends on

- [Module over a semiring](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 2013 edition, §10.1, (10.1), p. 60.
