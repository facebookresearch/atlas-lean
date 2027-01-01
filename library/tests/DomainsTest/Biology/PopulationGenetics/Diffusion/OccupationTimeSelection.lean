/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.OccupationTimeSelection

/-! # Tests of the selected and neutral occupation-time identities -/

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.OccupationTimeSelection

open MathlibExt.Biology.PopulationGenetics.Diffusion
open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
open MeasureTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ}

-- A discontinuous test on the lower half of the state interval.
private noncomputable def lowerHalf (x : Icc (0 : ℝ) 1) : ℝ :=
  if (x : ℝ) ≤ 1 / 2 then 1 else 0

example (hX : IsWrightFisherSolution 0 ℱ μ X) (h0 : ∀ᵐ ω ∂μ, X 0 ω = 1 / 2) :
    (∫ ω, (∫ t in (0 : ℝ)..(absorptionTime X ω : ℝ),
      lowerHalf ⟨X t.toNNReal ω, hX.1 _ _⟩) ∂μ) =
      ∫ x in (0 : ℝ)..1, neutralGreen (1 / 2) x * lowerHalf (projIcc 0 1 zero_le_one x) := by
  have hm : Measurable lowerHalf := measurable_const.ite
    (measurableSet_le measurable_subtype_coe measurable_const) measurable_const
  have hb : ∃ C, ∀ x, ‖lowerHalf x‖ ≤ C := by
    refine ⟨1, fun x => ?_⟩
    unfold lowerHalf
    split <;> simp
  refine (integral_occupationTime_selection hX h0 hm hb).2.2.2.1.trans ?_
  exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun _ hx =>
    congrArg (· * _) (selectionGreen_zero hx)

-- Unit reward recovers the mean time with nonzero selection.
example (hX : IsWrightFisherSolution 2 ℱ μ X) (h0 : ∀ᵐ ω ∂μ, X 0 ω = 1 / 3) :
    (∫ ω, (absorptionTime X ω : ℝ) ∂μ) = selectionMeanAbsorptionTime 2 (1 / 3) := by
  simpa [selectionMeanAbsorptionTime] using
    (integral_occupationTime_selection hX h0 (g := fun _ => 1)
      measurable_const ⟨1, fun _ => by simp⟩).2.2.2.1

-- At fixation the time spent at the fixed state before absorption is zero.
example (hX : IsWrightFisherSolution (-1) ℱ μ X) (h0 : ∀ᵐ ω ∂μ, X 0 ω = 1) :
    (∫ ω, (∫ t in (0 : ℝ)..(absorptionTime X ω : ℝ), X t.toNNReal ω) ∂μ) = 0 := by
  have h := integral_occupationTime_selection hX h0 (g := fun x => (x : ℝ))
    measurable_subtype_coe ⟨1, fun x => by rw [Real.norm_of_nonneg x.2.1]; exact x.2.2⟩
  exact h.2.2.2.1.trans (h.2.2.2.2 (.inr rfl))

end DomainsTest.Biology.PopulationGenetics.Diffusion.OccupationTimeSelection
