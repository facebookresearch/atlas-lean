/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Smoothing

/-!
The order-one grid has no nonconstant frequencies, and every
grid has zero error for the standard Gaussian law itself.
-/

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory
open scoped Real

example (μ : Measure ℝ) (T : ℝ) : fourierError μ T 1 = 0 := by simp [fourierError]

example {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) x| ≤ (√(2 * π))⁻¹ * (π / T) := by
  have h (N : ℕ) (_ : 0 < N) : fourierError (gaussianReal 0 1) T N ≤ 0 + 0 / N := by
    simp [fourierError, charError]
  exact (smoothing hT h x).trans_eq (zero_add _)

end BerryEsseen.VanBeek
