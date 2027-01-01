/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.ActinTurnover.Centered
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Two particles with independent standard Gaussian displacements -/

open Domains.Biology.PatternFormation.ActinTurnover MeasureTheory ProbabilityTheory Filter Topology

namespace DomainsTest.Biology.PatternFormation.ActinTurnover

noncomputable section

private def noise : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

private theorem noise_ok : IsOffset noise := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [noise, gaussianReal_map_neg]
  · simp [noise]
  · exact (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  · simp only [integral_id_gaussianReal, sub_zero] at h
    change 0 < ∫ x, x ^ 2 ∂gaussianReal 0 1
    rw [h]
    norm_num

-- The diagonal frequency in the two-particle identity is half the input frequency.
example (s : ℝ) : ∃ (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    (ν : ProbabilityMeasure ℝ),
    (∀ q, Tendsto (fun t => (law (by decide : 2 ≤ 2) noise q t).map distances) atTop (𝓝 μ) ∧
      Tendsto (fun t => (law (by decide : 2 ≤ 2) noise q t).map centered) atTop (𝓝 ν)) ∧
    charFun (ν : Measure ℝ) s =
      charFun (μ : Measure _) (WithLp.toLp 2 fun _ : Fin 1 => s / 2) := by
  obtain ⟨μ, ν, h, he⟩ := finite_centered_law (m := 1) (by decide) noise noise_ok
  exact ⟨μ, ν, h, by simpa [one_add_one_eq_two] using he s⟩

example (x : Fin 2 → ℝ) : centered x = distances x 0 / 2 := by
  simpa [one_add_one_eq_two] using centered_eq (m := 1) x

end

end DomainsTest.Biology.PatternFormation.ActinTurnover
