# Rank of free modules

Let $M$ be a free module over a semiring satisfying the strong rank condition: an injective linear map $R^n\to R^m$ between finite free modules over the semiring $R$ forces $n\le m$. Its cardinal rank equals the cardinality of the index set of Mathlib's chosen basis of $M$.

## Idea

In the integer lattice of pairs, the usual coordinate vectors are one possible basis; a shear gives another. Both require two indices even though their vectors differ.

## Statements

- [Counting the indices in a chosen free basis](counting-the-indices-in-a-chosen-free-basis.md) (`Module.Free.rank_eq_card_chooseBasisIndex`)

## In Mathlib

- [`rank_eq_one_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/FreeAndStrongRankCondition.lean#L101 "rank_eq_one_iff"): characterizing a free module of rank one by a single nonzero generator.
- [`rank_eq_card_basis`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean#L334 "rank_eq_card_basis"): the rank equals the size of a finite basis.
