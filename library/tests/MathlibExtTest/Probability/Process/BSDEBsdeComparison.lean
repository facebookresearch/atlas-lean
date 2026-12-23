/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BSDEBsdeComparison

/-! # Ordering expectations for a unit increase in both generator and terminal value -/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.BSDE
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Process.BSDEBsdeComparison

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hF : IsAugmentedBrownianFiltration P F B)
    {ξ : Ω → ℝ} (hξm : Measurable[F 1] ξ) (hξ : MemLp ξ 2 P)
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsBSDESolution P F B 1 (fun _ _ _ _ ↦ 1) (fun ω ↦ ξ ω + 1) Y₁ Z₁)
    (h₂ : IsBSDESolution P F B 1 (fun _ _ _ _ ↦ 0) ξ Y₂ Z₂)
    (hY₁ : Integrable (Y₁ (1 / 2)) P) (hY₂ : Integrable (Y₂ (1 / 2)) P) :
    (∫ ω, Y₂ (1 / 2) ω ∂P) ≤ ∫ ω, Y₁ (1 / 2) ω ∂P := by
  apply integral_mono_ae hY₂ hY₁
  exact MathlibExt.Probability.BSDEWanted.bsde_comparison hB hBc hF
    (fun _ _ ↦ isProgressive_const F (1 : ℝ)) (fun _ _ ↦ isProgressive_const F (0 : ℝ))
    (by simp [Real.volume_Ioc]) (by simp) (μ := 0) (by simp) (by simp)
    (hξm.add measurable_const) (hξ.add (memLp_const (1 : ℝ))) hξm hξ
    (ae_of_all _ fun ω ↦ le_add_of_nonneg_right zero_le_one) (by simp) h₁ h₂ (1 / 2) (by norm_num)

end MathlibExtTest.Probability.Process.BSDEBsdeComparison
