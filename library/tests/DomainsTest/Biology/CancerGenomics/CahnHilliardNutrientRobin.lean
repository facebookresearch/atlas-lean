/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.CahnHilliardNutrientRobin
import DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis

open MeasureTheory
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.CahnHilliardNutrientRobin
open DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
  (isBochnerSobolev_zero isWeakTimeDerivDual_zero isTraceOn_zero)

variable {d : ℕ} (Ω : Set (E d)) (T lamP lamA lamC χφ χσ A B K : ℝ) (m n h Ψ : ℝ → ℝ)

-- With zero data and no source at zero, one trace works for all three families of tests.
example (hh : h 0 = 0) (hΨ : deriv Ψ 0 = 0) :
    WeakSolution Ω T lamP lamA lamC χφ χσ A B K m n h Ψ 0 0 0 0 0 0 := by
  refine ⟨0, 0, 0, 0, 0, isBochnerSobolev_zero, isBochnerSobolev_zero, isBochnerSobolev_zero,
    isWeakTimeDerivDual_zero, isWeakTimeDerivDual_zero, Filter.Eventually.of_forall fun t ↦
      ⟨0, isTraceOn_zero, ?_, ?_, ?_⟩⟩
  · intro z Dz _; simp [hh]
  · intro z Dz _; simp [hΨ]
  · intro z Dz _ g _; simp

-- Both initial conditions require square-integrable data, independently of the boundary supply.
example {φ₀ σ₀ : E d → ℝ} {σInfty φ μ σ : ℝ → E d → ℝ}
    (hw : WeakSolution Ω T lamP lamA lamC χφ χσ A B K m n h Ψ φ₀ σ₀ σInfty φ μ σ) :
    MemLp φ₀ 2 (volume.restrict Ω) ∧ MemLp σ₀ 2 (volume.restrict Ω) := by
  obtain ⟨_, _, _, _, _, _, _, _, hφ, hσ, _⟩ := hw
  exact ⟨hφ.1, hσ.1⟩
