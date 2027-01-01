/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.BrewsterAngle

/-! # Tests for Brewster's angle and normal-incidence reflectance -/

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves Real WantedExt.Physics

-- For indices 1 and √3, incidence at π/3 eliminates only the in-plane reflection.
example :
    (cos (π / 3) - √3 * cos (π / 6)) / (cos (π / 3) + √3 * cos (π / 6)) ≠ 0 ∧
    (√3 * cos (π / 3) - cos (π / 6)) / (√3 * cos (π / 3) + cos (π / 6)) = 0 := by
  have hn : 0 < √(3 : ℝ) := by positivity
  have hne : (1 : ℝ) ≠ √3 := by
    intro h
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hs : snell 1 (√3) (π / 3) (π / 6) := by
    rw [snell, sin_pi_div_three, sin_pi_div_six, one_mul]
    ring
  have h := brewsterAngle_fresnelReflection one_pos hn hne
    (θ₁ := π / 3) (θ₂ := π / 6) (by constructor <;> linarith [pi_pos])
    (by constructor <;> linarith [pi_pos]) hs (by rw [sin_pi_div_three, one_mul]; linarith)
  simpa only [one_mul] using And.intro h.1 (h.2.1.mpr (h.2.2.1.mpr (by ring)))

-- At normal incidence from index 2 to index 1, the two reflectances are both 1/9.
example {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (π / 2)) (hs : snell 2 1 0 θ) :
    ((2 - cos θ) / (2 + cos θ)) ^ 2 = 1 / 9 ∧
    ((1 - 2 * cos θ) / (1 + 2 * cos θ)) ^ 2 = 1 / 9 := by
  have h := brewsterAngle_fresnelReflection (by norm_num) one_pos (by norm_num)
    ⟨le_rfl, pi_div_two_pos⟩ hθ hs (by simp)
  have hR : fresnelR 2 1 ^ 2 = 1 / 9 := by norm_num [fresnelR]
  simpa only [hR, cos_zero, mul_one, one_mul] using h.2.2.2 rfl
