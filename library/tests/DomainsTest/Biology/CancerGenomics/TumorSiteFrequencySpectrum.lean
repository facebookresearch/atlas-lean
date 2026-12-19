/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum

/-! # Tests for the analytic part of the exact tumour site frequency spectra -/

@[expose] public section

open Real Filter Topology Asymptotics
open Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS (bdSfsConstant bdSfsConstant_zero)

namespace DomainsTest.Biology.CancerGenomics.TumorSiteFrequencySpectrum

/-- A non-vacuity witness: division rate `2`, death rate `1`. -/
noncomputable def params21 : BirthDeathParams := ⟨2, 1, by norm_num, by norm_num⟩

-- `λ₀ = 1`, `p₀ = 1/2`, `q₀ = 1/2 = λ₀ / r₀`.
example : params21.netGrowthRate = 1 ∧ params21.extinctionProb = 1 / 2 ∧
    params21.survivalProb = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [params21, BirthDeathParams.netGrowthRate, BirthDeathParams.extinctionProb,
      BirthDeathParams.survivalProb]

-- At `N = 1` both observation times are `0`.
example : params21.fixedTime 1 = 0 ∧ params21.skeletonFixedTime 1 = 0 := by
  constructor <;>
    simp [params21, BirthDeathParams.fixedTime, BirthDeathParams.skeletonFixedTime,
      BirthDeathParams.survivalProb, BirthDeathParams.extinctionProb]

-- At `N = 3` a surviving tumour has expected size `3`: `(e^{λ₀ t₃} - p₀) / q₀ = 3`.
example : (exp (params21.netGrowthRate * params21.fixedTime 3) - params21.extinctionProb) /
    params21.survivalProb = 3 := by
  exact_mod_cast params21.fixedTime_spec (N := 3) (by norm_num)

-- Eq. (12) at `N = 2`: `∫₀^{1/2} (1 - y) dy = 3/8` and `∫₀^{1/2} (1 - y) y dy = 1/12`.
example : skeletonSpectrumIntegral 2 1 = 3 / 8 := by
  rw [skeletonSpectrumIntegral_eq 2 le_rfl]
  norm_num

example : skeletonSpectrumIntegral 2 2 = 1 / 12 := by
  rw [skeletonSpectrumIntegral_eq 2 (by norm_num)]
  norm_num

-- The finite-`N` value differs from its `N → ∞` limit `1 / (j (j+1)) = 1/2`.
example : skeletonSpectrumIntegral 2 1 ≠ 1 / (1 * (1 + 1)) := by
  rw [skeletonSpectrumIntegral_eq 2 le_rfl]
  norm_num

-- The same values from the integral itself, without the closed form.
example : skeletonSpectrumIntegral 2 2 = 1 / 12 := by
  rw [skeletonSpectrumIntegral, integral_one_sub_mul_pow]
  norm_num

-- `p₀ = 0` (no cell death) reduces the total-population integral to the skeleton one.
example : totalSpectrumIntegral 0 2 1 = 3 / 8 := by
  rw [totalSpectrumIntegral_zero, skeletonSpectrumIntegral_eq 2 le_rfl]
  norm_num

-- `p₀ = 0` reduces the series to its first term `1 / (j (j+1))`.
example (j : ℕ) : bdSfsConstant 0 j = 1 / ((j : ℝ) * (j + 1)) := bdSfsConstant_zero j

-- The large-`N` limit of eq. (20) and the high-frequency law at `p₀ = 1/2`.
example : Tendsto (fun N : ℕ ↦ totalSpectrumIntegral (1 / 2) N 3) atTop
    (𝓝 (bdSfsConstant (1 / 2) 3)) :=
  tendsto_totalSpectrumIntegral (by norm_num) (by norm_num) (by norm_num)

example : Tendsto (fun j : ℕ ↦ ((j : ℝ) * (j + 1)) * bdSfsConstant (1 / 2) j) atTop (𝓝 2) := by
  convert tendsto_mul_bdSfsConstant_atTop (p := 1 / 2) (by norm_num) (by norm_num) using 2
  norm_num

-- The low-frequency law: as `p → 1⁻` the `j = 2` series tends to `1/2`.
example : Tendsto (fun p : ℝ ↦ bdSfsConstant p 2) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  simpa using tendsto_bdSfsConstant_nhdsLT_one (j := 2) (by norm_num)

-- The series is positive and, for `p₀ = 1/2`, the effective high-frequency rate is `w / q₀ = 2w`.
example : 0 < bdSfsConstant (1 / 2) 1 := bdSfsConstant_pos (by norm_num) (by norm_num) le_rfl

example (w : ℝ) (N : ℕ) : (fun j : ℕ ↦ w * N * bdSfsConstant params21.extinctionProb j)
    ~[atTop] fun j : ℕ ↦ 2 * w * N * (1 / ((j : ℝ) * (j + 1))) := by
  have hq : params21.survivalProb = 1 / 2 := by
    norm_num [params21, BirthDeathParams.survivalProb, BirthDeathParams.extinctionProb]
  have h := params21.isEquivalent_spectrum_atTop w N
  rw [hq] at h
  refine h.congr_right (Eventually.of_forall fun j ↦ ?_)
  ring

-- The telescoping sum behind the `1/j` law.
example : HasSum (fun k : ℕ ↦ 1 / ((1 + (k : ℝ)) * (1 + k + 1))) 1 := by
  simpa using hasSum_one_div_mul_add_one (j := 1) le_rfl

end DomainsTest.Biology.CancerGenomics.TumorSiteFrequencySpectrum
