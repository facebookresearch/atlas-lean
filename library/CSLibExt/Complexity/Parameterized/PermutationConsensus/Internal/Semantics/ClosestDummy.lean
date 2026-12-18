/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount

/-! # Closest Dummy -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm MetaMathlibExt

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable abbrev moveCount (p : Perm α) : ℕ := Fintype.card α - cycleQuotientCount p

-- A still-unassigned support position is represented by a fresh dummy y.
-- Replacing it by an unused actual position z cannot make a target farther.
lemma moveCount_replace_dummy (A B : Perm α) {y z : α} (hyz : y ≠ z)
    (hy : B y = y) (hz : A z = z) :
    moveCount ((swap y z * A * swap y z)⁻¹ * B) ≤ moveCount (A⁻¹ * B) := by
  let S := swap y z
  let u := A⁻¹ y
  let D := A⁻¹ * B
  let V := swap u z * D
  have hz' : A⁻¹ z = z := A.injective (by simpa using hz.symm)
  have hu : u ≠ z := by
    intro e
    exact hyz ((A⁻¹).injective (e.trans hz'.symm))
  have he : A⁻¹ * S = swap u z * A⁻¹ := by
    rw [mul_swap_eq_swap_mul, hz']
  have hV : V y = z := by
    change swap u z (A⁻¹ (B y)) = z
    rw [hy]
    exact swap_apply_left _ _
  have hcycle : V.SameCycle y z := ⟨1, by simpa only [zpow_one] using hV⟩
  have hlen : cycleQuotientCount (S * V) = cycleQuotientCount V + 1 :=
    cycleQuotientCount_swap_mul_of_sameCycle hyz hcycle
  have hle : cycleQuotientCount D ≤ cycleQuotientCount V + 1 :=
    cycleQuotientCount_le_swap_mul_add_one ⟨u, z, hu, rfl⟩ D
  have hprod : (S * A * S)⁻¹ * B = S * V := by
    change (swap y z * A * swap y z)⁻¹ * B = _
    rw [mul_inv_rev, mul_inv_rev, swap_inv]
    change (S * (A⁻¹ * S)) * B = S * ((swap u z) * (A⁻¹ * B))
    rw [he]
    simp only [mul_assoc]
  change moveCount ((S * A * S)⁻¹ * B) ≤ moveCount D
  rw [hprod]
  unfold moveCount
  rw [hlen]
  omega

-- When the actual position is also fixed by the target, the distance is exact.
lemma moveCount_replace_dummy_eq (A B : Perm α) {y z : α} (hyz : y ≠ z)
    (hy : B y = y) (hz : A z = z) (hzb : B z = z) :
    moveCount ((swap y z * A * swap y z)⁻¹ * B) = moveCount (A⁻¹ * B) := by
  let S := swap y z
  let A' := S * A * S
  have hA' : A' y = y := by
    change swap y z (A (swap y z y)) = y
    rw [swap_apply_left, hz, swap_apply_right]
  have hrev := moveCount_replace_dummy A' B hyz.symm hzb hA'
  have hrestore : swap z y * A' * swap z y = A := by
    rw [swap_comm z y]
    change S * (S * A * S) * S = A
    have hS : S * S = 1 := by exact swap_mul_self _ _
    calc
      S * (S * A * S) * S = (S * S) * A * (S * S) := by simp only [mul_assoc]
      _ = A := by rw [hS, one_mul, mul_one]
  rw [hrestore] at hrev
  exact le_antisymm (moveCount_replace_dummy A B hyz hy hz) hrev

end Cslib.Complexity.PermutationConsensus.ClosestSearch
