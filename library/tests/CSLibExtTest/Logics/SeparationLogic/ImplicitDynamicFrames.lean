/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.ImplicitDynamicFrames.Correspondence
import CSLibExt.Logics.SeparationLogic.ImplicitDynamicFrames.ResourceAlgebras
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-! # Boundary cases for implicit dynamic frames -/

namespace Cslib.ImplicitDynamicFrames.Tests

private def half : Share := ⟨1 / 2, by constructor <;> norm_num⟩
private def full : Mask ℕ Unit := fun _ => ⟨1, zero_le_one, le_rfl⟩
private def halves : Mask ℕ Unit := fun _ => ⟨half.val, half.property.1.le, half.property.2⟩
private def five : Heap ℕ Unit := fun _ => .int 5
private def four : Heap ℕ Unit := fun _ => .int 4
private def env : Env Unit ℕ := fun _ => some (.obj 0)
private def atom : Assertion Unit Unit := .pointsTo (.var ()) () half (.int 5)

-- A zero mask forgets even the value used in a field equality.
example : restrict five Mask.empty = FracHeap.empty := by
  funext l
  simp [restrict, Mask.empty, FracHeap.empty]

example : ¬SelfFraming (fieldEq (O := ℕ) (.var ()) () (.int 5)) := by
  intro h
  have he : fieldEq (.var ()) () (.int 5) five Mask.empty env := ⟨0, rfl, rfl⟩
  have bad := h five Mask.empty env four he (by simp [Agree, Mask.empty])
  simp [fieldEq, Expr.eval, four] at bad

-- An infinite domain with more than the requested share still satisfies points-to.
example (n : ℕ) : (restrict five full (n, ())).isSome ∧
    atom.HoldsPartial (restrict five full) env := by
  exact ⟨rfl, (atom.correspondence five full env).mp ⟨0, rfl, half.property.2, rfl⟩⟩

-- A star can use the same cell on both sides, and the same split works for both semantics.
example : (Assertion.star atom atom).HoldsPartial (restrict five full) env := by
  apply ((Assertion.star atom atom).correspondence five full env).mp
  have h : atom.HoldsTotal five halves env := ⟨0, rfl, le_rfl, rfl⟩
  exact ⟨halves, halves, fun _ => (by norm_num : (1 / 2 : ℚ) + 1 / 2 = 1), h, h⟩

-- Different stored values block composition even though the masks sum to one.
example : ¬∃ h, (restrict four halves).Join (restrict five halves) h := by
  rw [FracHeap.exists_join_iff]
  rintro ⟨_, h⟩
  rw [mask_restrict, mask_restrict] at h
  have hp : 0 < (halves (0, ())).val := half.property.1
  have he := (total_restrict four halves _ hp).symm.trans
    ((h _ hp hp).trans (total_restrict five halves _ hp))
  exact (by decide : (4 : ℤ) ≠ 5) (Value.int.inj he)

-- A full share cannot be combined with another positive share.
example : ¬∃ h, (restrict five full).Join (restrict five halves) h := by
  rw [FracHeap.exists_join_iff, mask_restrict, mask_restrict]
  exact fun h => (not_le.mpr (lt_add_of_pos_right (1 : ℚ) half.property.1)) (h.1 (0, ()))

-- Null is a value, not an address, and two undefined variables do not witness equality.
example : ¬pointsTo .null () half (.int 5) five full env := by
  simp [pointsTo, Expr.eval]

example : ¬(Assertion.eq (.var ()) (.var ())).HoldsTotal five full (fun _ => none) := by
  simp [Assertion.HoldsTotal, Expr.eval]

end Cslib.ImplicitDynamicFrames.Tests
