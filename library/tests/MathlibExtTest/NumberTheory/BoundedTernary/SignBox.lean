/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.SignBox
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary

-- For distinct primitive characters, test the estimate at one half if the second
-- L-value there is nonnegative. Otherwise continuity supplies a zero below one.
example (ψ φ : SignCharacter) (hp : ψ.χ.IsPrimitive) (hp' : φ.χ.IsPrimitive)
    (hne : ψ ≠ φ) {Y : ℕ} (hy : 0 < Y) :
    ∃ s : ℝ, 1/2 ≤ s ∧ s < 1 ∧ ∀ B : ℝ,
      (↑(Y ^ 4 : ℕ) : ℝ) ^ (1 - s) * (1 + Real.log (↑(Y ^ 4 : ℕ))) ≤ B →
      ∃ ξ : SignCharacter, (ξ = ψ ∨ ξ = φ) ∧
        1 - s ≤ B ^ 3 * (ξ.L 1 + 11 * ((ψ.q * φ.q : ℕ) : ℝ) * (Y : ℝ) ^ (-s)) := by
  have hQ : 1 ≤ ((ψ.q * φ.q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos ψ.q) (NeZero.pos φ.q)
  have hφ : (φ.q : ℝ) ≤ ((ψ.q * φ.q : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ ψ.pos
  rcases le_or_gt 0 (φ.L (1/2)) with h | h
  · refine ⟨1/2, le_rfl, by norm_num, fun B hb => ⟨φ, Or.inr rfl, ?_⟩⟩
    exact SignCharacter.finite_lower (ψ := φ) (s := 1/2) hQ hφ (by norm_num) (by norm_num)
      hy le_rfl hb (Or.inl h)
  obtain ⟨s, ⟨hs, hs'⟩, hz⟩ := intermediate_value_Icc (by norm_num : (1/2 : ℝ) ≤ 1)
    φ.continuous_L.continuousOn (show (0 : ℝ) ∈ Set.Icc (φ.L (1/2)) (φ.L 1) from
      ⟨h.le, φ.L_one_pos.le⟩)
  have hu : s < 1 := hs'.lt_of_ne (by rintro rfl; exact φ.L_one_ne hz)
  obtain ⟨θ, hq, hv⟩ := ψ.exists_product φ hp hp' hne
  refine ⟨s, hs, hu, fun B hb => ⟨ψ, Or.inl rfl, ?_⟩⟩
  exact SignCharacter.finite_lower (ψ := ψ) hQ (by exact_mod_cast Nat.le_mul_of_pos_right _ φ.pos)
    (lt_of_lt_of_le (by norm_num) hs) hu hy le_rfl hb
    (Or.inr ⟨φ, θ, hφ, by exact_mod_cast hq.le, hz, hv⟩)
