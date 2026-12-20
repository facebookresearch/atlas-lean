/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.HelfrichSphereStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the second variation of the Helfrich sphere -/

namespace DomainsTest.Biology.Biophysics.HelfrichSphereStability

open WantedExt.Biology.Biophysics.HelfrichSphereStabilityWanted

private theorem sample_zero_mode_pressure : criticalPressure 3 (-1) 2 = 6 := by
  have h := criticalPressure_mul_cube 3 (-1) 2 (by norm_num)
  norm_num at h
  linarith

private theorem sample_zero_mode_coeff (p : ℝ) : modeCoeff 3 (-1) 2 p 0 = 2 * p - 3 := by
  rw [modeCoeff_eq_pressureGap _ _ _ _ _ (by norm_num), sample_zero_mode_pressure]
  norm_num
  ring

-- For k_c = 3, c₀ = -1, R = 2, the lower pressure threshold is 3/2, not p_c = 6.
example : criticalPressure 3 (-1) 2 = 6 ∧
    criticalPressure 3 (-1) 2 - 12 * 3 / 2 ^ 3 = 3 / 2 := by
  norm_num [sample_zero_mode_pressure]

-- Evaluate the coefficient directly below, at, and above the threshold.
example : modeCoeff 3 (-1) 2 1 0 = -1 ∧ modeCoeff 3 (-1) 2 (3 / 2) 0 = 0 ∧
    modeCoeff 3 (-1) 2 2 0 = 1 := by
  norm_num [sample_zero_mode_coeff]

-- Compare both sides of the pressure criterion without using the new theorem.
example : (0 ≤ modeCoeff 3 (-1) 2 1 0 ↔ criticalPressure 3 (-1) 2 - 12 * 3 / 2 ^ 3 ≤ 1) ∧
    (0 ≤ modeCoeff 3 (-1) 2 (3 / 2) 0 ↔ criticalPressure 3 (-1) 2 - 12 * 3 / 2 ^ 3 ≤ 3 / 2) ∧
    (0 ≤ modeCoeff 3 (-1) 2 2 0 ↔ criticalPressure 3 (-1) 2 - 12 * 3 / 2 ^ 3 ≤ 2) := by
  norm_num [sample_zero_mode_coeff, sample_zero_mode_pressure]

-- A client can use the pressure criterion without evaluating the coefficient.
example : 0 ≤ modeCoeff 3 (-1) 2 2 0 := by
  refine (modeCoeff_zero 3 (-1) 2 2 (hkc := by norm_num) (hR := by norm_num)).2.mpr ?_
  norm_num [sample_zero_mode_pressure]

private noncomputable def unitMode (l : ℕ) (i : ℕ) (m : Fin (2 * i + 1)) : ℂ :=
  if i = l ∧ m.val = 0 then 1 else 0

private theorem unitMode_variation (p : ℝ) {l L : ℕ} (hl : l < L) :
    secondVariation 1 0 1 p L (unitMode l) = modeCoeff 1 0 1 p l := by
  rw [secondVariation_single_mode 1 0 1 p (0 : Fin (2 * l + 1)) hl]
  · simp [unitMode]
  · intro i _ n hn
    rcases hn with hn | hn
    · simp [unitMode, hn]
    · have hn' : n ≠ 0 := fun h => hn (by simp [h])
      simp [unitMode, hn']

private theorem sample_pressure : criticalPressure 1 0 1 = 12 := by
  have h := criticalPressure_mul_cube 1 0 1 (by norm_num)
  norm_num at h
  exact h

-- The pressure threshold is 12, and the degree-two mode is negative one unit above it.
example : criticalPressure 1 0 1 = 12 ∧
    secondVariation 1 0 1 13 3 (unitMode 2) = -2 := by
  refine ⟨sample_pressure, ?_⟩
  rw [unitMode_variation 13 (by decide : 2 < 3),
    modeCoeff_eq_pressureGap _ _ _ _ _ (by norm_num), sample_pressure]
  norm_num

-- Degree one stays neutral even at a pressure where degree two is unstable.
example : secondVariation 1 0 1 13 2 (unitMode 1) = 0 := by
  rw [unitMode_variation 13 (by decide : 1 < 2),
    modeCoeff_eq_pressureGap _ _ _ _ _ (by norm_num)]
  norm_num

-- At equality, degree two is neutral and degree three has a positive contribution.
example : secondVariation 1 0 1 12 3 (unitMode 2) = 0 ∧
    secondVariation 1 0 1 12 4 (unitMode 3) = 60 := by
  constructor
  · rw [unitMode_variation 12 (by decide : 2 < 3),
      modeCoeff_eq_pressureGap _ _ _ _ _ (by norm_num), sample_pressure]
    norm_num
  · rw [unitMode_variation 12 (by decide : 3 < 4),
      modeCoeff_eq_pressureGap _ _ _ _ _ (by norm_num), sample_pressure]
    norm_num

example : 0 ≤ secondVariation 1 0 1 12 4 (unitMode 3) := by
  exact (secondVariation_nonneg_iff 1 0 1 12 (by norm_num) (by norm_num)).mpr
    (by rw [sample_pressure]) 4 (unitMode 3) (by simp [unitMode])

end DomainsTest.Biology.Biophysics.HelfrichSphereStability
