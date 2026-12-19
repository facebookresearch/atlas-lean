# The matrix of a basis-induced dual map

Let $(b_i)$ be a basis of a module $M$ over a commutative semiring $R$, with decidable equality on its index type. The basis-induced dual map (`Module.Basis.toDual`) sends a vector of $M$ to a linear functional on $M$ using its basis coordinates. For a basis vector $b_i$, that functional takes value one at $b_i$ and zero at $b_j$ for $j\ne i$.

Source: Mathlib, [`Module.Basis.toDual_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dual/Basis.lean#L56 "Module.Basis.toDual_apply").
