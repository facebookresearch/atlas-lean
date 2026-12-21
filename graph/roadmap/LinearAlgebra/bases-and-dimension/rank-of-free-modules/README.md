# Rank of free modules

Let $M$ be a module over a semiring $R$ satisfying the strong rank condition: an injective linear map $R^n\to R^m$ between finite free modules forces $n\le m$. For every basis of $M$ indexed by a set $I$, the cardinality of $I$ equals the cardinal rank of $M$.

## Idea

A basis is linearly independent, so its size is a lower bound for rank. It also spans the module, so no independent family can be larger. The two bounds agree, regardless of which basis is used.

## Statements

- [The cardinality of an arbitrary basis](counting-the-indices-in-a-chosen-free-basis.md) (`Module.Basis.mk_eq_rank''`)

## In Mathlib

- [`rank_eq_one_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/FreeAndStrongRankCondition.lean#L101 "rank_eq_one_iff"): characterizing a free module of rank one by a single nonzero generator.
- [`rank_eq_card_basis`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean#L334 "rank_eq_card_basis"): the rank equals the size of a finite basis.
- [`Module.Free.rank_eq_card_chooseBasisIndex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Free.lean#L156 "Module.Free.rank_eq_card_chooseBasisIndex"): applying the basis formula to the chosen basis of a free module.
