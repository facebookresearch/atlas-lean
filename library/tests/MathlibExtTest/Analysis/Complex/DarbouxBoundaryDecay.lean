/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.DarbouxBoundaryDecay

/-! # Tests of Darboux's coefficient decay theorem -/

namespace MathlibExtTest.Analysis.Complex.DarbouxBoundaryDecay

open Filter Topology WantedExt.Combinatorics.DarbouxBoundaryDecayWanted

-- For `k = 0` the comparison sequence is constant one, so the Taylor coefficients tend to zero.
example (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hclosed : ContinuousOn F (Metric.closedBall 0 1))
    (htrace : Continuous fun θ : ℝ => F (Complex.exp ((θ : ℂ) * Complex.I))) :
    Tendsto (fun n : ℕ => Complex.wimanTaylorCoefficient F (n + 1)) atTop (𝓝 0) := by
  have h := darboux_taylor_coefficient_isLittleO F 0 hF hclosed (contDiff_zero.mpr htrace)
  simp only [pow_zero, inv_one] at h
  exact (Asymptotics.isLittleO_one_iff ℝ).mp h

end MathlibExtTest.Analysis.Complex.DarbouxBoundaryDecay
