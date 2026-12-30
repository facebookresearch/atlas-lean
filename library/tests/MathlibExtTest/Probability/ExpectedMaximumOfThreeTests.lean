/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExpectedMaximumOfThree
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Tests for the best of three Gaussian draws

* The best of two standard Gaussian draws is about $0.564$ on average and the best of three about
  $0.846$.
* For independent Gaussian draws of mean $0$ and variance $4$, a symmetric law with a finite mean
  absolute value, the best of three is on average $3/2$ times the best of two.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.ExpectedMaximumOfThree

open MeasureTheory ProbabilityTheory MathlibExt.Probability.ExpectedMaximumOfThree

-- Bounds on the square root of π.
private lemma sqrt_pi_bounds : 1.772 < √Real.pi ∧ √Real.pi < 1.773 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d4]
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d4]

/-- The best of two standard Gaussian draws is about $0.564$ on average and the best of three about
$0.846$. -/
example :
    0.564 < ∫ x, max (x 0) (x 1) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) ∧
      ∫ x, max (x 0) (x 1) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) < 0.565 ∧
      0.846 < ∫ x, max (x 0) (max (x 1) (x 2)) ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 1) ∧
      ∫ x, max (x 0) (max (x 1) (x 2)) ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 1) <
        0.847 := by
  obtain ⟨h2, h3⟩ := integral_max_gaussianReal
  obtain ⟨hl, hu⟩ := sqrt_pi_bounds
  have hp : (0 : ℝ) < √Real.pi := by linarith
  rw [h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- For independent Gaussian draws of mean $0$ and variance $4$, a symmetric law with a finite mean
absolute value, the best of three is on average $3/2$ times the best of two. -/
example :
    ∫ x, max (x 0) (max (x 1) (x 2)) ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 4) =
      3 / 2 * ∫ x, max (x 0) (x 1) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 4) := by
  refine (integral_max_three_eq ?_ ?_).1
  · rw [gaussianReal_map_neg, neg_zero]
  · exact (memLp_id_gaussianReal 1).integrable le_rfl

end MathlibExtTest.Probability.ExpectedMaximumOfThree
