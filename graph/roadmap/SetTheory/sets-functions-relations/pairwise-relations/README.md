# Pairwise relations

A binary relation holds pairwise on its domain if it relates every ordered pair of distinct elements. Nothing is required on the diagonal.

## Idea

If the relation is not symmetric, both orders of each pair are still tested.

## Statements

- [Definition of pairwise relations (`Pairwise`)](definition-of-pairwise-relations.md).

## In Mathlib

- [Restricting a pairwise relation to a smaller set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Pairwise/Basic.lean#L75 "Set.Pairwise.mono").
- [Checking the pairwise condition on a directed union](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Pairwise/Lattice.lean#L34 "Set.pairwise_iUnion").
- [Passing a pairwise set condition to a duplicate-free list](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Pairwise/List.lean#L30 "List.Nodup.pairwise_of_set_pairwise").
- [The pairwise test is unchanged by bijective reindexing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Pairwise.lean#L26 "EquivLike.pairwise_comp_iff").
