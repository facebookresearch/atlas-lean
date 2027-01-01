/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.LaplaceDeterminacy

/-! Tests for the determination of measures and functions on the half-line by their Laplace
transforms: a measure with the transform of a Dirac mass, and a function with transform zero. -/

namespace MathlibExtTest.MeasureTheory.Measure.LaplaceDeterminacy

open _root_.MeasureTheory

/-- A finite measure on `[0, ∞)` with the integrals `e^{-n}` of the Dirac mass at `1` is that Dirac
mass. -/
example {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h : ∀ n : ℕ, ∫ t, Real.exp (-(n * t)) ∂μ = Real.exp (-n)) : μ = Measure.dirac 1 :=
  ext_of_forall_integral_exp_neg_natCast_mul_eq hμ (by simp) fun n ↦ by
    rw [h, integral_dirac, mul_one]

/-- A continuous function whose Laplace transform vanishes on a half-line vanishes on `[0, ∞)`. -/
example {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hfi : ∀ x : ℝ, 1 < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * f t) (Set.Ioi 0))
    (h : ∀ x : ℝ, 1 < x → ∫ t in Set.Ioi 0, Real.exp (-(x * t)) * f t = 0) {t : ℝ}
    (ht : 0 ≤ t) : f t = 0 :=
  eq_of_forall_integral_exp_neg_mul_eq (g := fun _ ↦ 0) hf continuousOn_const hfi (by simp)
    (by simpa using h) ht

end MathlibExtTest.MeasureTheory.Measure.LaplaceDeterminacy
