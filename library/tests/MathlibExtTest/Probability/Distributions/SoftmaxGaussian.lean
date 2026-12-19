/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.SoftmaxGaussian

/-! # Tests for softmax images of score laws -/

namespace ProbabilityTheory.SoftmaxGaussianTests

open MeasureTheory

-- Every one-dimensional Gaussian score maps to the sole simplex vertex, not a normal score.
private theorem simplex_vertex :
    ∀ᵐ x ∂(softmaxLaw (iidGaussianScores (Fin 1)) : Measure (Fin 1 → ℝ)), x 0 = 1 := by
  filter_upwards [softmaxLaw_simplex (iidGaussianScores (Fin 1))] with x hx
  simpa only [Fin.sum_univ_one] using hx.2

-- Uncentered logits: subtracting a common 7 leaves the log-ratio log(3), not 7 + log(3).
private theorem translated_atom :
    let P : ProbabilityMeasure (Fin 2 → ℝ) :=
      ⟨Measure.dirac ![7, 7 + Real.log 3], by infer_instance⟩
    (softmaxLaw P : Measure (Fin 2 → ℝ)).map (fun z => Real.log (z 1 / z 0)) =
      Measure.dirac (Real.log 3) := by
  intro P
  rw [map_logRatio_softmaxLaw P 1 0]
  change (Measure.dirac _).map (fun x : Fin 2 → ℝ => x 1 - x 0) = _
  rw [Measure.map_dirac' (by fun_prop)]
  congr 1
  simp

-- For a *nondegenerate* pair, the second parameter below is variance, not standard deviation.
private theorem contrast_distribution :
    (softmaxLaw (iidGaussianScores (Fin 2)) : Measure (Fin 2 → ℝ)).map
      (fun z => Real.log (z 0 / z 1)) = gaussianReal 0 2 :=
  map_logRatio_iidGaussianScores (by decide : (0 : Fin 2) ≠ 1)

-- Two different log-ratios sharing the third coordinate as denominator are correlated.
private theorem shared_reference :
    cov[fun z => Real.log (z 0 / z 2), fun z => Real.log (z 1 / z 2);
      (softmaxLaw (iidGaussianScores (Fin 3)) : Measure (Fin 3 → ℝ))] = 1 :=
  covariance_logRatio_iidGaussianScores (by decide) (by decide) (by decide)

end ProbabilityTheory.SoftmaxGaussianTests
