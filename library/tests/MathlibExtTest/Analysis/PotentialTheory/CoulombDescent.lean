/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PotentialTheory.CoulombDescent
import Mathlib.Tactic.NormNum

open Filter Real Topology MathlibExt.Analysis.PotentialTheory

-- The reference line itself diverges, but subtracting it gives the zero normalisation.
example :
    let k (z : ℝ) := -1 / (4 * π * √(1 + z ^ 2))
    Tendsto (fun N : ℝ ↦ ∫ z in -N..N, k z) atTop atBot ∧
      Tendsto (fun N : ℝ ↦ ∫ z in -N..N, k z - k z) atTop (𝓝 0) := by
  simpa only [one_pow, log_one, zero_div] using tendsto_coulomb_integral_sub_reference one_pos

-- At half the reference radius the sign of the logarithm is negative.
example : Tendsto (fun N : ℝ ↦ ∫ z in -N..N,
    -1 / (4 * π * √((1 / 2) ^ 2 + z ^ 2)) - -1 / (4 * π * √(1 + z ^ 2)))
    atTop (𝓝 (-log 2 / (2 * π))) := by
  simpa only [one_pow, one_div, log_inv] using
    (tendsto_coulomb_integral_sub_reference (r := 1 / 2) (by norm_num)).2
