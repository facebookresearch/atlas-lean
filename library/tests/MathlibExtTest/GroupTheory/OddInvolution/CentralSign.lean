/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import MathlibExt.GroupTheory.OddInvolution.CentralSign

open MathlibExt.GroupTheory.OddInvolution

-- The first large-order case has threshold eight. Use an element of order nine
-- and its inverse to cancel the first two squares.
example :
    ∃ μ : FreeGroup (Fin 3) →* Lamps (Multiplicative (ZMod 9)) (ZMod 2),
      μ threeSquares ≠ 1 ∧ μ threeSquares ^ 2 = 1 ∧
        ∀ a, μ (FreeGroup.of 0 ^ 9) * a = a * μ (FreeGroup.of 0 ^ 9) := by
  let x := Multiplicative.ofAdd (1 : ZMod 9)
  let g := ![x, x⁻¹, 1]
  have h : orderOf x = 9 := by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  obtain ⟨μ, hn, hz⟩ := finite_stage g (fun _ => FreeGroup.of 0) (fun _ => 9) 1
    (by rw [Nat.card_eq_fintype_card]; exact ⟨4, rfl⟩)
    (by simp [g, threeSquares])
    (by
      intro _ _
      rw [map_pow, FreeGroup.lift_apply_of]
      change x ^ 9 = 1
      simpa only [h] using pow_orderOf_eq_one x)
    (by
      intro i hi
      have : i = 0 := by omega
      left
      rw [this, FreeGroup.lift_apply_of]
      change 8 ≤ orderOf x
      rw [h]
      decide)
  exact ⟨μ, hn, (hz _ (Or.inl rfl)).1, (hz _ (Or.inr ⟨0, by exact Nat.zero_lt_one, rfl⟩)).2⟩
