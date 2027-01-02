/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92.ShortElements

open NumberField NumberField.RadicalTower Module

-- For the empty product the estimate still produces a nonzero integer.
example : ∃ x : 𝓞 ℚ, x ≠ 0 ∧ ∀ σ : ℚ →+* ℂ, ‖σ x‖ ≤ 4 := by
  obtain ⟨W, hw, hx⟩ := many_short (K := ℚ) (M := 1) (B := 1) one_pos one_pos (by simp)
    (RingEquiv.refl _) (fun _ ↦ rfl) ∅ (by simp) (by simp)
  have hp : W.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hw
  obtain ⟨x, h⟩ := hp
  exact ⟨x, (hx x h).1, by simpa using (hx x h).2.1⟩

#print axioms NumberField.RadicalTower.many_short
