/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.LogisticBranchingFrequency
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Tests for the equal-variance case of the Gillespie–Wright–Fisher generator and for the dual
generator: instances of `gillespieWrightFisherGenerator_eq_selectionMutationGenerator` and of
`dualGenerator_one_zero` with both sides computed by hand. -/

open MathlibExt.Probability.LogisticBranching
open MathlibExt.Biology.PopulationGenetics.Diffusion (asgGenerator selectionMutationGenerator)

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.LogisticBranchingFrequency

open Domains.Biology.PopulationGenetics.Diffusion.LogisticBranchingFrequency

theorem deriv_sq_fun : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by
  funext y
  simp

/-- With `m = 1`, `sp = 1`, `sm = 0`, `v = 1`, `θp = 1`, `θm = 0`, the Gillespie–Wright–Fisher
generator applied to `y ↦ y ^ 2` at `w = 1 / 2` is `1 / 4 · 1 + (2 / 4) / 2 · 2 = 3 / 4`. -/
theorem gwf_sq : gillespieWrightFisherGenerator 1 1 0 1 1 1 0 (fun y => y ^ 2) (1 / 2) = 3 / 4 := by
  simp [gillespieWrightFisherGenerator, deriv_sq_fun]
  norm_num

/-- With `α = -1 / 2`, `θ₁ = 1` and `θ₂ = 0`, the Wright–Fisher generator applied to `y ↦ y ^ 2` at
`x = 1 / 2` is `(1 / 4) / 2 · 2 + (-1 / 8 + 1 / 4) · 1 = 3 / 8`, and twice it is the value `3 / 4`
of `gwf_sq` (`m + v = 2`). -/
example : selectionMutationGenerator (-1 / 2) 1 0 (fun y => y ^ 2) (1 / 2) = 3 / 8 ∧
    gillespieWrightFisherGenerator 1 1 0 1 1 1 0 (fun y => y ^ 2) (1 / 2) =
      (1 + 1) * selectionMutationGenerator (-(1 - 0) / (1 + 1)) (2 * 1 / (1 + 1))
        (2 * 0 / (1 + 1)) (fun y => y ^ 2) (1 / 2) := by
  have h : selectionMutationGenerator (-1 / 2) 1 0 (fun y => y ^ 2) (1 / 2) = 3 / 8 := by
    simp [selectionMutationGenerator, deriv_sq_fun]
    norm_num
  refine ⟨h, ?_⟩
  rw [gillespieWrightFisherGenerator_eq_selectionMutationGenerator 1 1 0 1 1 0 (by norm_num)]

/-- With `σ = 2`, `n = 2` and `f k = (1 / 2) ^ k`, both generators give `-1 / 4`:
`dualGenerator 1 0 2` gives `(1 + 0) (1 / 2 - 1 / 4) + 2 · 2 (1 / 8 - 1 / 4)` and `asgGenerator 2`
gives `2 · 2 (1 / 8 - 1 / 4) + 1 · (1 / 2 - 1 / 4)`. -/
example : dualGenerator 1 0 2 (fun k => (1 / 2 : ℝ) ^ k) 2 = -1 / 4 ∧
    asgGenerator 2 (fun k => (1 / 2 : ℝ) ^ k) 2 = -1 / 4 ∧
    dualGenerator 1 0 2 (fun k => (1 / 2 : ℝ) ^ k) 2 =
      asgGenerator 2 (fun k => (1 / 2 : ℝ) ^ k) 2 := by
  refine ⟨?_, ?_, dualGenerator_one_zero 2 _ 2⟩
  · simp [dualGenerator]
    norm_num
  · simp [asgGenerator]
    norm_num

end DomainsTest.Biology.PopulationGenetics.Diffusion.LogisticBranchingFrequency
