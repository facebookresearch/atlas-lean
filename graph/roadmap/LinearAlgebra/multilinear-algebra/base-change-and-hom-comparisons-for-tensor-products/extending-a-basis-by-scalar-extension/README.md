# Extending a basis by scalar extension

Let $R$ be a commutative semiring, $A$ an $R$-algebra and $(b_i)$ an $R$-basis of $M$. The scalar extension $A\otimes_R M$ has an $A$-basis on the same indices, consisting of the vectors $1\otimes b_i$.

## Idea

Only the allowed coefficients change. The index of a coordinate does not need to record a choice of basis for the larger scalar algebra itself.

## Statements

- [Coordinates after extending the scalar algebra](coordinates-after-extending-the-scalar-algebra.md) (`Algebra.TensorProduct.basis`)

## In Mathlib

- [Transporting a basis along a specified base-change map (`IsBaseChange.basis`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/IsBaseChangeFree.lean#L32 "IsBaseChange.basis").
