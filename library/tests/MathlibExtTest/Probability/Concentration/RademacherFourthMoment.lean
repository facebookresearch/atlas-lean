/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.RademacherFourthMoment
import MathlibExtTest.Probability.Streaming.AMSSketch
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for moments and small-ball bounds of Rademacher sums -/

open MeasureTheory ProbabilityTheory MathlibExtTest.Probability.Streaming.AMS

namespace MathlibExtTest.Probability.Concentration.RademacherFourthMoment

-- On the five-coin space, weights 1, -2, 0, 0, 0 give absolute values 1 and 3.
example : (∫ ω, (signs 0 ω - 2 * signs 1 ω) ^ 2 ∂coins) = 5 ∧
    (∫ ω, (signs 0 ω - 2 * signs 1 ω) ^ 4 ∂coins) = 41 := by
  obtain ⟨h₂, h₄, -⟩ := rademacher_sum_fourth_moment ![1, -2, 0, 0, 0]
    (fun i => (signs_measurable i).aemeasurable) (fun i => ae_of_all _ (signs_sign i))
    signs_mean signs_fourWise
  norm_num [Fin.sum_univ_five, sub_eq_add_neg] at h₂ h₄ ⊢
  exact ⟨h₂, h₄⟩

-- Full independence suffices. At t = 0 the strict tail excludes the atom at zero.
example {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [hμ : IsProbabilityMeasure μ] (a : Fin n → ℝ) {ε : Fin n → Ω → ℝ}
    (hmeas : ∀ i, Measurable (ε i)) (hsign : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1)
    (hmean : ∀ i, μ[ε i] = 0) (hind : iIndepFun ε μ) (ha : 0 < ∑ i, a i ^ 2) :
    1 / 12 ≤ μ.real {ω | (∑ i, a i ^ 2) / 2 ≤ (∑ i, a i * ε i ω) ^ 2} ∧
      1 / 3 ≤ μ.real {ω | ∑ i, a i * ε i ω ≠ 0} := by
  have hfour : MathlibExt.Probability.Streaming.AMS.FourWiseIndependent ε μ :=
    fun _ _ => hind.precomp Subtype.val_injective
  have hm := fun i => (hmeas i).aemeasurable (μ := μ)
  have h₂ := (rademacher_sum_fourth_moment a hm hsign hmean hfour).1
  obtain ⟨hhalf, ht⟩ := rademacher_sum_small_ball a hm hsign hmean hfour ha
  rw [h₂] at hhalf
  exact ⟨hhalf, by simpa using ht 0 (by simp)⟩

end MathlibExtTest.Probability.Concentration.RademacherFourthMoment
