/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HierarchicalDirichletProcess

/-! Tests for the weights of the hierarchical Dirichlet process: the conditional laws of the
proportions at concrete base weights, the Dirac fallback, the coordinate laws of the kernel, the
law for a nonpositive level two concentration, and the almost-sure statements. -/

open MeasureTheory Finset
open scoped ENNReal

namespace MathlibExtTest.Probability.HierarchicalDirichletProcess

open ProbabilityTheory

/-- With base weights `v n = (1/2) ^ (n + 1)` and `β = 2`, the first proportion is uniform:
`W₀ ∼ Beta(2 v₀, 2 (1 - v₀)) = Beta(1, 1)`. -/
example : hdpBreakLaw 2 (fun n ↦ (1 / 2 : ℝ) ^ (n + 1)) 0 = betaMeasure 1 1 := by
  norm_num [hdpBreakLaw]

/-- The second proportion for the same base weights:
`W₁ ∼ Beta(2 v₁, 2 (1 - v₀ - v₁)) = Beta(1/2, 1/2)`. -/
example : hdpBreakLaw 2 (fun n ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 = betaMeasure (1 / 2) (1 / 2) := by
  norm_num [hdpBreakLaw, Finset.sum_range_succ]

/-- A zero base weight makes the first Beta parameter vanish: the factor falls back to `δ₀`. -/
example (β : ℝ) (n : ℕ) : hdpBreakLaw β 0 n = Measure.dirac 0 := by
  simp [hdpBreakLaw]

/-- So does a nonpositive level two concentration. -/
example (v : ℕ → ℝ) (n : ℕ) : hdpBreakLaw 0 v n = Measure.dirac 0 := by
  simp [hdpBreakLaw]

/-- The `n`-th coordinate of the kernel has law `hdpBreakLaw β v n`. -/
example (β : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    (hdpBreakKernel β v).map (fun w ↦ w n) = hdpBreakLaw β v n := by
  rw [hdpBreakKernel_apply]
  exact (measurePreserving_eval_infinitePi (hdpBreakLaw β v) n).map_eq

example : IsProbabilityMeasure (hdpWeightMeasure 1 one_pos 1) := inferInstance

/-- Almost surely the first proportion is `Beta(2 V₀, 2 (1 - V₀))` for `α = 1`, `β = 2`. -/
example : ∀ᵐ v ∂gemMeasure 1 one_pos,
    hdpBreakLaw 2 v 0 = betaMeasure (2 * v 0) (2 * (1 - v 0)) := by
  filter_upwards [ae_hdpBreakLaw_eq_betaMeasure 1 one_pos two_pos] with v hv
  simpa using hv 0

example (α β : ℝ) (hα : 0 < α) : ∀ᵐ z ∂hdpWeightMeasure α hα β, 0 ≤ z 0 ∧ z 0 ≤ 1 :=
  (ae_hdpWeightMeasure_mem_Icc α hα β).mono fun _ h ↦ h 0

/-- With a negative level two concentration every weight is `0`. -/
example : hdpWeightMeasure 1 one_pos (-1) = Measure.dirac 0 :=
  hdpWeightMeasure_of_nonpos 1 one_pos (by norm_num)

/-- For `β > 0` the first two weights sum to at most `1`, almost surely. -/
example (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) : ∀ᵐ z ∂hdpWeightMeasure α hα β, z 0 + z 1 ≤ 1 := by
  filter_upwards [ae_hasSum_hdpWeightMeasure α hα hβ, ae_hdpWeightMeasure_mem_Icc α hα β]
    with z hz hI
  have h := sum_le_hasSum (range 2) (fun i _ ↦ (hI i).1) hz
  simpa [Finset.sum_range_succ] using h

end MathlibExtTest.Probability.HierarchicalDirichletProcess
