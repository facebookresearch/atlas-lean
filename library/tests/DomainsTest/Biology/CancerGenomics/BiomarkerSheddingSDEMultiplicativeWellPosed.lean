/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.BiomarkerSheddingSDEMultiplicativeWellPosed

/-! A constant positive source with nonzero drift and diffusion. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
open WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted

example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P) :
    ∃ C, IsSolutionFrom P F W (fun _ ↦ 2) 3 (fun y ↦ y) 0 1 C ∧
      ∀ t, C t =ᵐ[P] multPath 1 3 1 (fun _ ↦ 2) W t ∧ ∀ᵐ ω ∂P, 0 < C t ω := by
  have h := multiplicative_wellPosed hW hWc hWF hInd
    (f := fun _ ↦ 2) continuous_const (fun _ _ ↦ by norm_num)
    (c₀ := 1) zero_lt_one 3 1
  obtain ⟨C, hC⟩ := h.1
  exact ⟨C, by simpa only [one_mul] using hC, h.2.2 C hC⟩
