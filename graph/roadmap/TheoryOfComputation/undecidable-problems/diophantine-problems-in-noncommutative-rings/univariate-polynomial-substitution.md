# Evaluation of a univariate polynomial in an algebra

Let $R$ be a commutative semiring with identity and $B$ a unital associative $R$-algebra. Thus $B$ is a semiring with a unital homomorphism from $R$ into its center; multiplication in $B$ need not be commutative.

Evaluation gives a bijection from $B$ to the set of $R$-algebra homomorphisms from the [polynomial ring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) $R[t]$ to $B$. It takes $b\in B$ to the unique such homomorphism sending $t$ to $b$. The inverse takes a homomorphism $h$ to $h(t)$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Polynomial.aevalEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/AlgebraMap.lean#L233-L247).
