# The constant polynomial map

Let $R$ be a semiring with identity, not necessarily commutative. The constant polynomial map is the unital semiring homomorphism $C:R\to R[T]$ that sends $a\in R$ to the [polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) with constant coefficient $a$ and all higher coefficients zero. The case $1=0$ is allowed.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Algebra/Polynomial/Basic.lean`: [Polynomial.C](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L351-L358) and [Polynomial.coeff_C](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L538-L540).
