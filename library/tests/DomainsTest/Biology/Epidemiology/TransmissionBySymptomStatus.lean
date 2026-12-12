/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.TransmissionBySymptomStatus

import Mathlib.Tactic.NormNum

/-!
# Tests for the decomposition of transmission by symptom status

Values of `neverSymptomaticShare` at the boundary and at the source's scenarios (10% or 30% never
symptomatic with relative infectiousness 75% or 100%), and a non-vacuity witness for
`transmission_decomposition`: a point-mass incubation period and the uniform infectiousness profile
on `[0, 1]` satisfy its hypotheses, as do the profile itself in item 3 and complete isolation in
item 4; complete isolation prevents exactly `T_s`, so the bound of item 4 is attained; and with
symptom onset at infection the shares after and before onset are `28 / 37` and `0` at the source's
baseline.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.TransmissionBySymptomStatus

open Domains.Biology.Epidemiology.TransmissionBySymptomStatus
open MeasureTheory ProbabilityTheory Set

/-! ### `neverSymptomaticShare` -/

example (r : ℝ) : neverSymptomaticShare 0 r = 0 := by simp [neverSymptomaticShare]

example : neverSymptomaticShare 1 1 = 1 := by norm_num [neverSymptomaticShare]

/-- Without symptomatic infections and without transmission the quotient is `0 / 0 = 0`. -/
example : neverSymptomaticShare 1 0 = 0 := by norm_num [neverSymptomaticShare]

/-- 10% never symptomatic, 75% as infectious: about 8% of transmission. -/
example : neverSymptomaticShare (1 / 10) (3 / 4) = 1 / 13 := by norm_num [neverSymptomaticShare]

/-- 30% never symptomatic, as infectious as symptomatic infections: 30% of transmission. -/
example : neverSymptomaticShare (3 / 10) 1 = 3 / 10 := by norm_num [neverSymptomaticShare]

/-! ### A non-vacuity witness -/

/-- The uniform infectiousness profile on `[0, 1]`. -/
noncomputable def uniformProfile : ℝ → ℝ := (Icc 0 1).indicator 1

theorem uniformProfile_nonneg : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ uniformProfile τ := fun τ _ =>
  indicator_nonneg (fun _ _ => zero_le_one) τ

theorem integral_uniformProfile : ∫ τ in Ici 0, uniformProfile τ = 1 := by
  rw [uniformProfile, integral_indicator measurableSet_Icc, Measure.restrict_restrict
    measurableSet_Icc, inter_eq_left.2 Icc_subset_Ici_self]
  simp

/-- All four items of `transmission_decomposition` apply to a point-mass incubation period at day
`5`, the uniform profile on `[0, 1]` and the source's baseline `p = 0.3`, `r = 0.75`. -/
example :
    neverSymptomaticShare (3 / 10) (3 / 4) + symptomaticShare (3 / 10) (3 / 4)
        (cdf (Measure.dirac 5)) uniformProfile +
      presymptomaticShare (3 / 10) (3 / 4) (cdf (Measure.dirac 5)) uniformProfile = 1 ∧
    isolationPreventedShare (3 / 10) (3 / 4) (Measure.dirac 5) uniformProfile (fun _ _ => 1) ≤
      symptomaticShare (3 / 10) (3 / 4) (cdf (Measure.dirac 5)) uniformProfile ∧
    symptomaticShare (3 / 10) (3 / 4) (cdf (Measure.dirac 5)) uniformProfile ≤
      symptomaticShare (3 / 10) (3 / 4) (cdf (Measure.dirac 5)) uniformProfile := by
  have h := transmission_decomposition (Measure.dirac 5) (p := 3 / 10) (r := 3 / 4)
    ⟨by norm_num, by norm_num⟩ (by norm_num) uniformProfile uniformProfile_nonneg
    integral_uniformProfile
  exact ⟨h.1.1, (h.2.2.2 _ fun _ _ _ _ => ⟨zero_le_one, le_rfl⟩).1,
    (h.2.2.1 uniformProfile uniformProfile_nonneg integral_uniformProfile fun _ => le_rfl).1⟩

/-- With symptom onset at infection (incubation period `0`), symptomatic infections transmit only
after onset: at the source's baseline `T_s = 1 - 9 / 37 = 28 / 37`, for every infectiousness
profile. -/
example (I : ℝ → ℝ) (hI1 : ∫ τ in Ici 0, I τ = 1) :
    symptomaticShare (3 / 10) (3 / 4) (cdf (Measure.dirac 0)) I = 28 / 37 := by
  have h : ∫ τ in Ici 0, cdf (Measure.dirac 0) τ * I τ = ∫ τ in Ici 0, I τ :=
    setIntegral_congr_fun measurableSet_Ici fun τ hτ => by
      rw [cdf_eq_real, Measure.dirac_real_apply_of_mem (show (0 : ℝ) ∈ Iic τ from hτ), one_mul]
  rw [symptomaticShare, h, hI1]
  norm_num [neverSymptomaticShare]

/-- With symptom onset at infection, there is no transmission before onset: `T_ps = 0`. -/
example (I : ℝ → ℝ) :
    presymptomaticShare (3 / 10) (3 / 4) (cdf (Measure.dirac 0)) I = 0 := by
  have h : ∫ τ in Ici 0, (1 - cdf (Measure.dirac 0) τ) * I τ = ∫ _ in Ici (0 : ℝ), (0 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ici fun τ hτ => by
      rw [cdf_eq_real, Measure.dirac_real_apply_of_mem (show (0 : ℝ) ∈ Iic τ from hτ), sub_self,
        zero_mul]
  rw [presymptomaticShare, h, integral_zero, mul_zero]

/-- The isolation ceiling is attained: immediate and complete isolation at onset (`e = 1`)
prevents exactly the share `T_s`, for every incubation law and infectiousness profile. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (p r : ℝ) (I : ℝ → ℝ) :
    isolationPreventedShare p r μ I (fun _ _ => 1) = symptomaticShare p r (cdf μ) I := by
  rw [isolationPreventedShare, symptomaticShare]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  dsimp only
  rw [setIntegral_const, smul_eq_mul, mul_one, cdf_eq_real]

end DomainsTest.Biology.Epidemiology.TransmissionBySymptomStatus
