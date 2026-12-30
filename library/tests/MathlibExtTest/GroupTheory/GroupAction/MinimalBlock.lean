/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupAction.MinimalBlock
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Int.Units

/-!
# Minimal blocks in the regular action of the Klein four-group

The stabilizer of a two-point subgroup acts primitively on it. The stabilizer of the whole
set does not act primitively on the whole set.
-/

open MulAction
open scoped Pointwise

namespace MinimalBlockTest

private abbrev V := ℤˣ × ℤˣ
private abbrev axis : Set V := (MonoidHom.snd ℤˣ ℤˣ).ker

private theorem axis_block : IsBlock V axis :=
  isBlock_subgroup (s := (MonoidHom.snd ℤˣ ℤˣ).ker)

private theorem axis_nontrivial : axis.Nontrivial :=
  ⟨(1, 1), rfl, (-1, 1), rfl, by decide⟩

example : IsPreprimitive (stabilizer V axis) axis := by
  apply (axis_block.isPreprimitive_stabilizer_iff_minimal axis_nontrivial).mpr
  intro C _ hC
  have heq : axis = {(1, 1), (-1, 1)} := by
    ext ⟨x, y⟩
    change y = 1 ↔ _
    rcases Int.units_eq_one_or x with rfl | rfl <;> simp
  rw [heq] at hC
  have hlt := Set.ncard_lt_ncard hC
  rw [Set.ncard_pair (by decide)] at hlt
  have : Finite C := ((Set.Finite.insert _ (Set.finite_singleton _)).subset hC.1).to_subtype
  exact Set.ncard_le_one_iff_subsingleton.mp (Nat.le_of_lt_succ hlt)

example : ¬ IsPreprimitive (stabilizer V (Set.univ : Set V)) (Set.univ : Set V) := by
  intro hp
  have hout : (1, -1) ∉ axis := by
    change (-1 : ℤˣ) ≠ 1
    decide
  have hproper : axis ⊂ Set.univ := ⟨Set.subset_univ _, fun h ↦ hout (h (Set.mem_univ _))⟩
  have hnt := axis_nontrivial.mono hproper.1
  exact axis_nontrivial.not_subsingleton
    ((IsBlock.univ.isPreprimitive_stabilizer_iff_minimal hnt).mp hp axis axis_block hproper)

end MinimalBlockTest
