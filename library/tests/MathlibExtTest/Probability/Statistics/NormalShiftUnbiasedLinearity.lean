/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.NormalShiftUnbiasedLinearity

/-!
# Tests for unbiased estimation in the normal shift model

* `normalShiftLaw J h` is a probability measure whose marginals are `multivariateGaussian h J⁻¹`
  and the uniform law `volume` on the unit interval.
* No randomized estimator is unbiased for the minimum of the two coordinates of the shift in the
  two-dimensional normal shift model with identity precision: that estimand is positively
  homogeneous but not linear.
-/

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open WantedExt.Economics.PositiveHomogeneousUnbiasedEstimator

namespace MathlibExtTest.Probability.Statistics.NormalShiftUnbiasedLinearity

example {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ) (h : EuclideanSpace ℝ (Fin k)) :
    IsProbabilityMeasure (normalShiftLaw J h) := by
  unfold normalShiftLaw
  infer_instance

example {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ) (h : EuclideanSpace ℝ (Fin k)) :
    (normalShiftLaw J h).fst = multivariateGaussian h J⁻¹ ∧
      (normalShiftLaw J h).snd = (volume : Measure I) := by
  simp [normalShiftLaw]

-- `min (h 0) (h 1)` vanishes at both unit vectors and is `1` at their sum.
example (T : EuclideanSpace ℝ (Fin 2) × I → ℝ) (hT : Measurable T)
    (hInt : ∀ h, Integrable T (normalShiftLaw 1 h)) :
    ¬ ∀ h : EuclideanSpace ℝ (Fin 2), ∫ x, T x ∂normalShiftLaw 1 h = min (h 0) (h 1) := by
  intro hUnbiased
  have hhom : ∀ γ : ℝ, 0 ≤ γ → ∀ h : EuclideanSpace ℝ (Fin 2),
      min ((γ • h) 0) ((γ • h) 1) = γ * min (h 0) (h 1) := fun γ hγ h => by
    simp [mul_min_of_nonneg _ _ hγ]
  have hlin := (homogeneousEstimand_eq_normalShiftMoment 1 Matrix.PosDef.one
    (fun h => min (h 0) (h 1)) T hT hhom hInt hUnbiased).2
  have h0 := hlin (EuclideanSpace.single 0 1)
  have h1 := hlin (EuclideanSpace.single 1 1)
  have h2 := hlin (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  rw [WithLp.ofLp_add, add_dotProduct, ← h0, ← h1] at h2
  simp at h2

end MathlibExtTest.Probability.Statistics.NormalShiftUnbiasedLinearity
