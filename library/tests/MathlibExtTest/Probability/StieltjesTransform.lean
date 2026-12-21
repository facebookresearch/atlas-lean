/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StieltjesTransform

open MeasureTheory ProbabilityTheory

/-- The Stieltjes transform of the point mass at `0` at `z = i` is the integral of `(x - i)⁻¹`. -/
example : resolventTransform (Measure.dirac (0 : ℝ)) Complex.I =
    ∫ x : ℝ, ((x : ℂ) - Complex.I)⁻¹ ∂(Measure.dirac (0 : ℝ)) :=
  ((stieltjesTransform_upperHalfPlane (Measure.dirac (0 : ℝ))).1 Complex.I (by simp)).2

/-- The Stieltjes transform of the point mass at `0` is holomorphic on the upper half-plane. -/
example : DifferentiableOn ℂ (resolventTransform (Measure.dirac (0 : ℝ)) : ℂ → ℂ)
    {z : ℂ | 0 < z.im} :=
  (stieltjesTransform_upperHalfPlane (Measure.dirac (0 : ℝ))).2
