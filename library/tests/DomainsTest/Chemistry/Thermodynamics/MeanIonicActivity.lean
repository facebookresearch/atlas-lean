/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.MeanIonicActivity

/-!
# Checks for the mean ionic activity coefficient, molality and activity

The examples cover a 1:1 electrolyte whose two coefficients differ, equal coefficients, the
degenerate case of no ions, the single-electrolyte molality of a 1:2 salt, and the chemical
potential and activity results at concrete values, which shows that their hypotheses can hold
together.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.MeanIonicActivity.Tests

open Domains.Chemistry.Thermodynamics.RelativeActivityPotential

-- A 1:1 electrolyte with $\gamma_+ = 4$ and $\gamma_- = 1$ has $\gamma_\pm = 2$, not their mean.
private theorem one_one_example : meanIonicActivityCoefficient 1 1 4 1 = 2 := by
  rw [meanIonicActivityCoefficient, show ((4 : ℝ) ^ 1 * 1 ^ 1) = 2 ^ (2 : ℕ) by norm_num]
  rw [show (1 : ℝ) / ((1 : ℕ) + (1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

-- Equal positive coefficients give that coefficient, for every electrolyte with an ion.
private theorem equal_coefficients {νc νa : ℕ} (hν : νc + νa ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    meanIonicActivityCoefficient νc νa γ γ = γ := by
  rw [meanIonicActivityCoefficient, ← pow_add, one_div, ← Nat.cast_add,
    Real.pow_rpow_inv_natCast hγ hν]

-- With no ions the exponent $1/0$ is read as $0$, so the coefficient is $1$ for any inputs.
private theorem no_ions (γc γa : ℝ) : meanIonicActivityCoefficient 0 0 γc γa = 1 := by
  simp [meanIonicActivityCoefficient]

-- The logarithm identity at $\gamma_+ = 4$, $\gamma_- = 1$ for a 1:1 electrolyte.
private theorem one_one_log :
    Real.log (meanIonicActivityCoefficient 1 1 4 1) = Real.log 4 / 2 := by
  rw [log_meanIonicActivityCoefficient 1 1 (by norm_num) (by norm_num)]
  norm_num

-- A 1:2 salt such as CaCl₂ at solute molality $m_B$ has $m_\pm = 4^{1/3}m_B$.
private theorem one_two_molality (mB : ℝ) (hmB : 0 ≤ mB) :
    meanIonicMolality 1 2 (1 * mB) (2 * mB) = (4 : ℝ) ^ (1 / (3 : ℝ)) * mB := by
  have h := meanIonicMolality_natCast_mul (νc := 1) (νa := 2) (by norm_num) hmB
  push_cast at h
  rw [h]
  norm_num

-- A 1:1 electrolyte with charge numbers $+1$ and $-1$ at $R = 2$, $T = 3$, unit coefficients,
-- ion molalities $2$ and standard molality $1$: the solute's relative activity is $4$.
private theorem one_one_solute_activity (μc₀ μa₀ F φ : ℝ) :
    relativeActivity
        ((1 : ℕ) * electrochemicalPotential μc₀ 2 3 F 1 φ (1 * 2 / 1) +
          (1 : ℕ) * electrochemicalPotential μa₀ 2 3 F (-1) φ (1 * 2 / 1))
        ((1 : ℕ) * μc₀ + (1 : ℕ) * μa₀) 2 3 F 0 φ = 4 := by
  rw [relativeActivity_eq_meanIonicActivity_pow μc₀ μa₀ F φ (νc := 1) (νa := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), meanIonicActivity, equal_coefficients (by norm_num) (by norm_num),
    meanIonicMolality, show ((2 : ℝ) ^ 1 * 2 ^ 1) = 2 ^ (2 : ℕ) by norm_num,
    show (1 : ℝ) / ((1 : ℕ) + (1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  norm_num

end Domains.Chemistry.Thermodynamics.MeanIonicActivity.Tests
