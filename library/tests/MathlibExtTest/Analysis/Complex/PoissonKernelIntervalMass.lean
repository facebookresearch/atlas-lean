/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.PoissonKernelIntervalMass

/-! # Tests for the Poisson kernel mass on the interval `[1, 3]` -/

open Filter Real MathlibExt.Analysis.Complex
open scoped Topology

namespace MathlibExtTest.Analysis.Complex

private noncomputable abbrev mass (w y : ℝ) : ℝ :=
  π⁻¹ * ∫ x in (1 : ℝ)..3, y / ((x - w) ^ 2 + y ^ 2)

-- Centering at the left endpoint with height equal to the interval length gives a quarter mass.
example : mass 1 2 = 1 / 4 := by
  calc
    mass 1 2 = π⁻¹ * (arctan ((3 - 1) / 2) - arctan ((1 - 1) / 2)) :=
      (poissonKernel_intervalMass_eq_and_tendsto (s := 1) (t := 3) (by norm_num) 1).1 2 two_pos
    _ = 1 / 4 := by
      norm_num [arctan_one]
      field_simp

-- Move the center across the fixed interval: exterior, endpoint, interior, endpoint, exterior.
example : Tendsto (mass 0) (𝓝[>] 0) (𝓝 0) := by
  convert (poissonKernel_intervalMass_eq_and_tendsto (s := 1) (t := 3) (by norm_num) 0).2 using 2
  norm_num

example : Tendsto (mass 1) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  convert (poissonKernel_intervalMass_eq_and_tendsto (s := 1) (t := 3) (by norm_num) 1).2 using 2
  norm_num

example : Tendsto (mass 2) (𝓝[>] 0) (𝓝 1) := by
  convert (poissonKernel_intervalMass_eq_and_tendsto (s := 1) (t := 3) (by norm_num) 2).2 using 2
  norm_num

example : Tendsto (mass 3) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  convert (poissonKernel_intervalMass_eq_and_tendsto (s := 1) (t := 3) (by norm_num) 3).2 using 2
  norm_num

example : Tendsto (mass 4) (𝓝[>] 0) (𝓝 0) := by
  convert (poissonKernel_intervalMass_eq_and_tendsto (s := 1) (t := 3) (by norm_num) 4).2 using 2
  norm_num

end MathlibExtTest.Analysis.Complex
