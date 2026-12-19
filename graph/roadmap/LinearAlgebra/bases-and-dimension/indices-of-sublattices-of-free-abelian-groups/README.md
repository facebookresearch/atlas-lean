# Indices of sublattices of free abelian groups

Let an abelian group and an additive subgroup each have an integer basis indexed by the same finite set with decidable equality. The subgroup index is the absolute value of the determinant of the subgroup basis vectors expressed in the ambient basis.

## Idea

Changing the orientation of either basis can reverse a determinant's sign. Its absolute value retains the number of cosets without retaining that choice.

## Statements

- [The determinant formula for subgroup index](the-determinant-formula-for-subgroup-index.md) (`AddSubgroup.index_eq_natAbs_det`)

## In Mathlib

- [Reading an index from Smith normal form, including deficient rank (`Module.Basis.SmithNormalForm.toAddSubgroup_index_eq_ite`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/Int.lean#L150 "Module.Basis.SmithNormalForm.toAddSubgroup_index_eq_ite").
- [Counting the residue classes modulo a positive integer in a finite free abelian group (`ModN.natCard_eq`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/ModN.lean#L112 "ModN.natCard_eq").
