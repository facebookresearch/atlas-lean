/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Chemistry.EinsteinCoefficients

/-!
# Einstein coefficient corollaries for unequal degeneracies

For degeneracies two and three and positive energy gap `ω`, the example checks the absorption
coefficient ratio, the equilibrium density at temperature `ω / log 2`, and the spontaneous
emission coefficient when Planck's law holds with unit speed of light.
-/

namespace PhyslibExtTest.Chemistry.EinsteinCoefficients

open Chemistry.FiniteEnsembles

example (ω A B₁₂ B₂₁ : ℝ) (u : ℝ → ℝ)
    (hω : 0 < ω) (hA : 0 < A) (hB₁₂ : 0 < B₁₂) (hB₂₁ : 0 < B₂₁)
    (hu : ∀ T : ℝ, 0 < T → 0 < u T)
    (hBalance : ∀ T : ℝ, 0 < T →
      (2 * boltzmannProb (twoLevelEnergy ω) (1 / T) 0) * B₁₂ * u T =
        (3 * boltzmannProb (twoLevelEnergy ω) (1 / T) 1) * (A + B₂₁ * u T))
    (hUnbounded : Filter.Tendsto u Filter.atTop Filter.atTop) :
    B₁₂ = (3 / 2 : ℝ) * B₂₁ ∧
      u (ω / Real.log 2) = A / B₂₁ ∧
      ((∀ T : ℝ, 0 < T →
        u T = (ω ^ 3 / Real.pi ^ 2) * (1 / (Real.exp (ω / T) - 1))) →
        A = B₂₁ * (ω ^ 3 / Real.pi ^ 2)) := by
  have hResult := PhyslibExt.Physics.einstein_coefficients_from_detailed_balance
    2 3 1 ω 1 A B₁₂ B₂₁ u
    (fun T => 2 * boltzmannProb (twoLevelEnergy ω) (1 / T) 0)
    (fun T => 3 * boltzmannProb (twoLevelEnergy ω) (1 / T) 1)
    (by decide) (by decide) zero_lt_one hω zero_lt_one hA hB₁₂ hB₂₁ hu
    (fun T _ => mul_pos (by norm_num) (boltzmannProb_pos _ _ _))
    (fun T _ => mul_pos (by norm_num) (boltzmannProb_pos _ _ _))
    (by
      intro T hT
      simp only [one_mul, Nat.cast_ofNat]
      have hp := (boltzmannProb_pos (twoLevelEnergy ω) (1 / T) 0).ne'
      field_simp)
    (by simpa only [one_mul] using hBalance) hUnbounded
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTemperature : 0 < ω / Real.log 2 := div_pos hω hLog
  have hExponent : ω / (ω / Real.log 2) = Real.log 2 := by
    field_simp
  have hDensity := hResult.2.1 (ω / Real.log 2) hTemperature
  simp only [one_mul, hExponent, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hDensity
  refine ⟨?_, ?_, ?_⟩
  · norm_num at hResult
    linarith [hResult.1]
  · norm_num at hDensity
    exact hDensity
  · intro hPlanck
    have hRatio := hResult.2.2 1 zero_lt_one (by simpa using hPlanck)
    simp only [one_mul, one_pow, mul_one] at hRatio
    have hAeq := (div_eq_iff hB₂₁.ne').mp hRatio
    simpa only [mul_comm] using hAeq

end PhyslibExtTest.Chemistry.EinsteinCoefficients
