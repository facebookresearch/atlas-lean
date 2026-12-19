# Finite lower bounds for cardinal rank

For a module over a nontrivial semiring and a natural number $n$, the cardinal rank is at least $n$ if and only if the module contains an indexed linearly independent family of $n$ vectors.

## Idea

For the integer lattice in two coordinates, its coordinate vectors witness rank at least two. The same finite-witness question makes sense for modules whose rank is an infinite cardinal.

## Statements

- [Finite lower bounds for rank](finite-lower-bounds-for-rank.md) (`Module.le_rank_iff`)

## In Mathlib

- [Finiteness of a basis index set in the presence of a finite spanning set (`basis_finite_of_finite_spans`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Basis/Cardinality.lean#L58 "basis_finite_of_finite_spans").
- [Cardinal rank of a product of free modules (`rank_prod`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Constructions.lean#L149 "rank_prod").
- [Rank of the zero submodule (`rank_bot`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Subsingleton.lean#L32 "rank_bot").
