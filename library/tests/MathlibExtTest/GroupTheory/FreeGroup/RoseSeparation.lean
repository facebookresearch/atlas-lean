/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.FreeGroup.RoseSeparation
import Mathlib.Tactic.NormNum

open FreeGroup Function
noncomputable section
namespace RoseSeparationTest

private abbrev a : FreeGroup Bool := of false
private abbrev b : FreeGroup Bool := of true
private abbrev H := Subgroup.closure ({a} : Set (FreeGroup Bool))
private def ρ : FreeGroup Bool →* Equiv.Perm (Fin 3) := lift fun l : Bool ↦
  if l then Equiv.swap 1 2 else Equiv.swap 0 1

-- No *normal* overgroup of ⟨a⟩ can exclude this outsider, a conjugate of a.
-- The finite action construction produces an overgroup of index at most five.
example : ∃ K : Subgroup (FreeGroup Bool), H ≤ K ∧ K.FiniteIndex ∧ b * a * b⁻¹ ∉ K ∧ ¬K.Normal ∧
    K.index ≤ 5 := by
  let K₀ := (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)).comap ρ
  have le₀ : H ≤ K₀ := (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr (by
    change ρ a 2 = 2; decide))
  have ne : b * a * b⁻¹ ∉ H := fun h ↦ (show b * a * b⁻¹ ∉ K₀ by
    change ¬(ρ (b * a * b⁻¹)) 2 = 2
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv]; decide) (le₀ h)
  obtain ⟨K, hK, idx, out, size⟩ := RoseSeparation.finite_overgroup {a} {b * a * b⁻¹} H
    (by simp) (by simpa using ne)
  have ex := out _ (Finset.mem_singleton_self _)
  refine ⟨K, hK, idx, ex, fun hn ↦ ex (hn.conj_mem a (hK (Subgroup.subset_closure rfl)) b), ?_⟩
  refine size.trans ?_
  have word : b * a * b⁻¹ = FreeGroup.mk [(true, true), (false, true), (true, false)] := by
    change _ = FreeGroup.mk ([(true, true)] ++ [(false, true)] ++ [(true, false)])
    rw [← mul_mk, ← mul_mk]; rfl
  have bound : (b * a * b⁻¹).norm ≤ 3 := by
    rw [word]; exact FreeGroup.norm_mk_le
  have eq : a ≠ b * a * b⁻¹ := fun h ↦ ne (h ▸ (Subgroup.subset_closure rfl : a ∈ H))
  simp [Finset.sum_insert, eq, norm_of]; omega

end RoseSeparationTest
end
