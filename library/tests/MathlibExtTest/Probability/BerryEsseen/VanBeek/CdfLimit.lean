/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.CdfLimit

/-!
In the limit a point mass at the shift contributes the upper
value, and the reflected estimate at zero compares two equal
Gaussian distribution functions.
-/

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

example (x : ℝ) : Tendsto
    (fun n : ℕ => ∫ z, saw ((z - x) / n) ∂Measure.dirac x) atTop (𝓝 (1 / 2)) := by
  have he : cdf (Measure.dirac x) x - 1 / 2 = 1 / 2 := by
    norm_num [cdf_eq_real, Measure.real, Measure.dirac_apply_of_mem]
  rw [← he]
  exact tendsto_saw_integral _ tendsto_natCast_atTop_atTop _

example : cdf (gaussianReal 0 1) 0 - cdf (gaussianReal 0 1) 0 ≤
    cdf (gaussianReal 0 1) (-0) - cdf (gaussianReal 0 1) (-0) := by
  simpa only [gaussianReal_map_neg, neg_zero] using reflect_cdf_le (gaussianReal 0 1) 0

end BerryEsseen.VanBeek
