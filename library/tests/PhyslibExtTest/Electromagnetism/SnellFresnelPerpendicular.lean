/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.SnellFresnelPerpendicular
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for perpendicular polarization

## i. Equal indices

An absent reflected wave may have zero frequency, even at oblique incidence.
-/

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves WantedExt.Physics

example {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {A : ℂ} (hA : A ≠ 0) :
    ∃ φ ∈ Set.Ico 0 (Real.pi / 2), snell 1 1 θ φ ∧
      (0 : ℂ) / A = ↑(-Real.sin (θ - φ) / Real.sin (θ + φ)) := by
  have h := snellFresnelPerpendicular (n₁ := 1) (n₂ := 1) (c := 1) (ω := 1) (θᵢ := θ)
    (E₀' := 0) (E₀'' := A) (ω' := 0) (ω'' := 1)
    (kx := Real.cos θ) (ky := Real.sin θ) (kx' := 0) (ky' := 0)
    (kx'' := Real.cos θ) (ky'' := Real.sin θ)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one ⟨hθ.1.le, hθ.2⟩ hA
    (by simp) (by simp) le_rfl (by simp [Real.cos_sq_add_sin_sq]) (by simp)
    (by simp [Real.cos_sq_add_sin_sq]) (by simp) (by simp)
  have hlow := (neg_lt_zero.mpr Real.pi_div_two_pos).trans hθ.1
  have hprop := Real.sin_lt_sin_of_lt_of_le_pi_div_two hlow.le le_rfl hθ.2
  obtain ⟨φ, hφ, hs, hout⟩ := h.2.2 (by simpa using hprop)
  have he : θ = φ := Real.injOn_sin ⟨hlow.le, hθ.2.le⟩
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hφ.1, hφ.2.le⟩ (by simpa [snell] using hs)
  exact ⟨φ, hφ, hs, (hout (by simp [he])).2.2.1 hθ.1⟩

/-! ## ii. Unequal indices at normal incidence -/

example : ‖(-1 : ℂ) / 2‖ ^ 2 = 1 / 4 ∧
    ‖(-1 : ℂ) / 2‖ ^ 2 + 3 * ‖(1 : ℂ) / 2‖ ^ 2 = 1 := by
  have h := snellFresnelPerpendicular (n₁ := 1) (n₂ := 3) (c := 1) (ω := 1) (θᵢ := 0)
    (E₀ := 2) (E₀' := -1) (E₀'' := 1) (ω' := 1) (ω'' := 1)
    (kx := 1) (ky := 0) (kx' := -1) (ky' := 0) (kx'' := 3) (ky'' := 0)
    zero_lt_one (by norm_num) zero_lt_one zero_lt_one ⟨le_rfl, Real.pi_div_two_pos⟩
    two_ne_zero (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intros; ring) (by intros; norm_num; ring)
  obtain ⟨φ, hφ, hs, hout⟩ := h.2.2 (by norm_num)
  have he : φ = 0 := by
    apply Real.injOn_sin ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hφ.1, hφ.2.le⟩
      ⟨neg_nonpos.mpr Real.pi_div_two_pos.le, Real.pi_div_two_pos.le⟩
    simpa [snell, eq_comm] using hs
  have hr := hout (by simp [he])
  constructor
  · rw [hr.2.2.2.2.1 rfl]
    norm_num [fresnelR]
  · simpa only [he, Real.cos_zero, mul_one, div_one] using hr.2.2.2.2.2
