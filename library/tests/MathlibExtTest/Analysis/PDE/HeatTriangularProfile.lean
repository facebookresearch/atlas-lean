/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.HeatTriangularProfile

namespace MathlibExtTest.Analysis.PDE.HeatTriangularProfile

open Filter Topology Set Real ProbabilityTheory MathlibExt.Analysis.PDE.HeatKernel

/-! ### The profile -/

-- The profile is `1` at the apex, `1 / 2` halfway down, and `0` at and beyond the outer corners.
example : triangularProfile 0 = 1 := by
  simp [triangularProfile_apply]

example : triangularProfile (1 / 2) = 1 / 2 := by
  norm_num [triangularProfile_apply, abs_of_pos]

example : triangularProfile 1 = 0 ∧ triangularProfile (-1) = 0 ∧ triangularProfile (-3) = 0 := by
  norm_num [triangularProfile_apply]

/-! ### The closed form -/

-- At `x = 0`, with `s = 4 √t`, the closed form is `erf (1 / s) + (s / √π) (e^{-1/s²} - 1)`.
example (t : ℝ) : triangularProfileHeat 0 t =
    erf (1 / (4 * √t)) + 4 * √t / √π * (rexp (-(1 / (4 * √t)) ^ 2) - 1) := by
  have h : ((0 : ℝ) - 1) / (4 * √t) = -(1 / (4 * √t)) := by ring
  simp only [triangularProfileHeat, zero_add, zero_div, h, erf_neg, erf_zero, neg_sq, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, exp_zero]
  ring

-- At time `t = 1` the closed form at `0` is the heat-kernel convolution of the profile at time
-- `4`.
example : heatSolution triangularProfile (4 * 1) 0 = triangularProfileHeat 0 1 :=
  heatSolution_triangularProfile one_pos 0

-- The values stay in `[0, 1]`.
example : triangularProfileHeat 0 1 ∈ Icc 0 1 ∧ triangularProfileHeat 3 (1 / 4) ∈ Icc 0 1 :=
  ⟨triangularProfileHeat_mem_Icc one_pos 0, triangularProfileHeat_mem_Icc (by norm_num) 3⟩

/-! ### The equation and the initial trace -/

-- The heat equation `u_t = 4 u_xx` at `(x, t) = (1 / 2, 1)`.
example : HasDerivAt (fun τ => triangularProfileHeat (1 / 2) τ)
    (4 * deriv (deriv fun y => triangularProfileHeat y 1) (1 / 2)) 1 :=
  triangularProfileHeat_isBoundedSolution.2.1 1 one_pos (1 / 2)

-- At the apex `x = 0`, a corner of the profile, the solution tends to `1` as `t → 0⁺`.
example : Tendsto (fun t => triangularProfileHeat 0 t) (𝓝[>] 0) (𝓝 1) := by
  have h := triangularProfileHeat_isBoundedSolution.2.2.2 0
  simpa [triangularProfile_apply] using h

-- At the outer corner `x = 1` it tends to `0`.
example : Tendsto (fun t => triangularProfileHeat 1 t) (𝓝[>] 0) (𝓝 0) := by
  have h := triangularProfileHeat_isBoundedSolution.2.2.2 1
  simpa [triangularProfile_apply] using h

end MathlibExtTest.Analysis.PDE.HeatTriangularProfile
