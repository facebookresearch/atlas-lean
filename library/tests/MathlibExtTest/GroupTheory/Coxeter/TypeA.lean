/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Coxeter.TypeA

/-!
# Tests for the Coxeter group of type `Aₙ`
-/

@[expose] public section

namespace MathlibExtTest.GroupTheory.Coxeter.TypeA

-- The isomorphism and the images of the simple reflections.
noncomputable example (n : ℕ) : (CoxeterMatrix.A n).Group ≃* Equiv.Perm (Fin (n + 1)) :=
  CoxeterMatrix.groupAMulEquivPerm n

example : CoxeterMatrix.groupAMulEquivPerm 3 ((CoxeterMatrix.A 3).simple 1) = Equiv.swap 1 2 := by
  rw [CoxeterMatrix.groupAMulEquivPerm_simple]
  rfl

-- The image of a product of two simple reflections is a product of transpositions, evaluated at a
-- point.
example : CoxeterMatrix.groupAMulEquivPerm 2
    ((CoxeterMatrix.A 2).simple 0 * (CoxeterMatrix.A 2).simple 1) 2 = 0 := by
  rw [map_mul, CoxeterMatrix.groupAMulEquivPerm_simple, CoxeterMatrix.groupAMulEquivPerm_simple]
  decide

-- The orders of the Coxeter groups `A₁`, `A₂`, `A₃`.
example : Nat.card (CoxeterMatrix.A 1).Group = 2 := by
  rw [CoxeterMatrix.nat_card_groupA]; rfl

example : Nat.card (CoxeterMatrix.A 2).Group = 6 := by
  rw [CoxeterMatrix.nat_card_groupA]; rfl

example : Nat.card (CoxeterMatrix.A 3).Group = 24 := by
  rw [CoxeterMatrix.nat_card_groupA]; rfl

-- The inverse sends adjacent transpositions back to simple reflections.
example : (CoxeterMatrix.groupAMulEquivPerm 4).symm
    (Equiv.swap (2 : Fin 4).castSucc (2 : Fin 4).succ) = (CoxeterMatrix.A 4).simple 2 :=
  CoxeterMatrix.groupAMulEquivPerm_symm_swap 2

-- The simple reflections of the Coxeter system on permutations.
example : (CoxeterMatrix.coxeterSystemPerm 2).simple 1 = Equiv.swap 1 2 := by
  rw [CoxeterMatrix.coxeterSystemPerm_simple]
  rfl

end MathlibExtTest.GroupTheory.Coxeter.TypeA
