# Substitution in a free associative algebra

Let $R$ be a commutative semiring with identity, $A$ a set and $B$ a unital associative $R$-algebra, not necessarily commutative. Here $B$ is a semiring with a unital homomorphism from $R$ into its center.

Every map $f\colon A\to B$ extends uniquely to an $R$-algebra homomorphism $R\langle A\rangle\to B$ from the [free associative algebra](free-associative-algebra.md). This gives a bijection between assignments of values to the letters and homomorphisms preserving scalars, addition, multiplication, zero and one. Its inverse reads off the images of the generators. The bijection includes the empty assignment when $A$ is empty.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`FreeAlgebra.lift` and its inverse and uniqueness laws](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/FreeAlgebra.lean#L304-L421).
