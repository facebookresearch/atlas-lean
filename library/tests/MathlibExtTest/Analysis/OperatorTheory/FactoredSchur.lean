/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.OperatorTheory.FactoredSchur
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.OperatorTheory.FactoredSchur.Tests

local notation "μ" => Measure.restrict volume (Set.Ioo (0 : ℝ) 1)

private lemma eLpNorm_const_one (r : ℝ≥0∞) :
    eLpNorm (fun _ : ℝ => (1 : ℝ≥0)) r μ ≤ 1 := by
  by_cases hr_top : r = ⊤
  · subst hr_top
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun _ => by simp)
  · by_cases hr0 : r = 0
    · rw [hr0, eLpNorm_exponent_zero aestronglyMeasurable_const]; exact zero_le_one
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top aestronglyMeasurable_const]
      simp

-- Case 1 < p < ∞: unit kernel on (0, 1)² with p = q = 2 maps 1 to 1 with ‖T‖ ≤ 1.
example :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      ‖T‖ ≤ 1 ∧
      ∀ᵐ x ∂μ,
        Integrable
          (fun y : ℝ => (1 : ℂ) * ((memLp_const (1 : ℂ)).toLp _ : Lp ℂ 2 μ) y) μ ∧
        T ((memLp_const (1 : ℂ)).toLp _) x = 1 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h2 : (2 : ℝ≥0∞).HolderConjugate 2 := by
    refine ENNReal.holderConjugate_iff.mpr ?_
    simpa only [one_div] using ENNReal.inv_two_add_inv_two
  obtain ⟨T, hTnorm, hT⟩ :=
    factored_schur_bound μ μ 2 2 h2
      (fun _ _ => (1 : ℂ)) (fun _ _ => (1 : ℝ≥0)) (fun _ _ => (1 : ℝ≥0)) 1 1
      measurable_const measurable_const measurable_const
      (fun _ _ => by simp)
      (Eventually.of_forall fun _ => by simpa using eLpNorm_const_one 2)
      (Eventually.of_forall fun _ => by simpa using eLpNorm_const_one 2)
  let f : Lp ℂ 2 μ := (memLp_const (1 : ℂ)).toLp _
  have hf : (f : ℝ → ℂ) =ᵐ[μ] fun _ => 1 := (memLp_const (1 : ℂ)).coeFn_toLp
  refine ⟨T, by simpa using hTnorm, ?_⟩
  filter_upwards [hT f] with x ⟨hInt, hx⟩
  refine ⟨hInt, ?_⟩
  rw [hx]
  calc
    ∫ y, (1 : ℂ) * f y ∂μ = ∫ _ : ℝ, (1 : ℂ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf] with y hy
      simp [hy]
    _ = 1 := by simp [integral_const, measureReal_def]

-- Case p = 1, q = ∞: unit kernel on (0, 1)² maps 1 to 1 with ‖T‖ ≤ 1.
example :
    ∃ T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ,
      ‖T‖ ≤ 1 ∧
      ∀ᵐ x ∂μ,
        Integrable
          (fun y : ℝ => (1 : ℂ) * ((memLp_const (1 : ℂ)).toLp _ : Lp ℂ 1 μ) y) μ ∧
        T ((memLp_const (1 : ℂ)).toLp _) x = 1 := by
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have h1 : (1 : ℝ≥0∞).HolderConjugate ⊤ := ENNReal.holderConjugate_iff.mpr (by simp)
  obtain ⟨T, hTnorm, hT⟩ :=
    factored_schur_bound μ μ 1 ⊤ h1
      (fun _ _ => (1 : ℂ)) (fun _ _ => (1 : ℝ≥0)) (fun _ _ => (1 : ℝ≥0)) 1 1
      measurable_const measurable_const measurable_const
      (fun _ _ => by simp)
      (Eventually.of_forall fun _ => by simpa using eLpNorm_const_one ⊤)
      (Eventually.of_forall fun _ => by simpa using eLpNorm_const_one 1)
  let f : Lp ℂ 1 μ := (memLp_const (1 : ℂ)).toLp _
  have hf : (f : ℝ → ℂ) =ᵐ[μ] fun _ => 1 := (memLp_const (1 : ℂ)).coeFn_toLp
  refine ⟨T, by simpa using hTnorm, ?_⟩
  filter_upwards [hT f] with x ⟨hInt, hx⟩
  refine ⟨hInt, ?_⟩
  rw [hx]
  calc
    ∫ y, (1 : ℂ) * f y ∂μ = ∫ _ : ℝ, (1 : ℂ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf] with y hy
      simp [hy]
    _ = 1 := by simp [integral_const, measureReal_def]

-- Case p = ∞, q = 1: unit kernel on (0, 1)² maps 1 to 1 with ‖T‖ ≤ 1.
example :
    ∃ T : Lp ℂ ⊤ μ →L[ℂ] Lp ℂ ⊤ μ,
      ‖T‖ ≤ 1 ∧
      ∀ᵐ x ∂μ,
        Integrable
          (fun y : ℝ => (1 : ℂ) * ((memLp_const (1 : ℂ)).toLp _ : Lp ℂ ⊤ μ) y) μ ∧
        T ((memLp_const (1 : ℂ)).toLp _) x = 1 := by
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  have htop : (⊤ : ℝ≥0∞).HolderConjugate 1 := ENNReal.holderConjugate_iff.mpr (by simp)
  obtain ⟨T, hTnorm, hT⟩ :=
    factored_schur_bound μ μ ⊤ 1 htop
      (fun _ _ => (1 : ℂ)) (fun _ _ => (1 : ℝ≥0)) (fun _ _ => (1 : ℝ≥0)) 1 1
      measurable_const measurable_const measurable_const
      (fun _ _ => by simp)
      (Eventually.of_forall fun _ => by simpa using eLpNorm_const_one 1)
      (Eventually.of_forall fun _ => by simpa using eLpNorm_const_one ⊤)
  let f : Lp ℂ ⊤ μ := (memLp_const (1 : ℂ)).toLp _
  have hf : (f : ℝ → ℂ) =ᵐ[μ] fun _ => 1 := (memLp_const (1 : ℂ)).coeFn_toLp
  refine ⟨T, by simpa using hTnorm, ?_⟩
  filter_upwards [hT f] with x ⟨hInt, hx⟩
  refine ⟨hInt, ?_⟩
  rw [hx]
  calc
    ∫ y, (1 : ℂ) * f y ∂μ = ∫ _ : ℝ, (1 : ℂ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf] with y hy
      simp [hy]
    _ = 1 := by simp [integral_const, measureReal_def]

end MathlibExt.Analysis.OperatorTheory.FactoredSchur.Tests
