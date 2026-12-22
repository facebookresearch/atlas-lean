# The canonical unital semiring map from the natural numbers

Let $A$ be a semiring with identity, allowing multiplication to be nonassociative and noncommutative. The canonical map from $\mathbb N$ to $A$ sends $0$ to zero and $n+1$ to the image of $n$ plus one. As a unital semiring homomorphism it preserves zero, one, addition and multiplication. It need not be injective: no characteristic-zero hypothesis is imposed.

## Sources

- Mathlib, [`Nat.castRingHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Cast/Basic.lean#L61 "Nat.castRingHom").
