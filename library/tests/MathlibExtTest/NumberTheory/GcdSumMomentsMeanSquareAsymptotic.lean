/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMomentsMeanSquareAsymptotic

open Filter Asymptotics Polynomial MetaMathlibExt

-- At integral cutoffs the estimate includes the final summand.
example : ∃ (P : ℝ[X]) (C : ℝ),
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, gcdSumMean n ^ 2 - N * P.eval (Real.log N))
      =O[atTop] fun N => (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (C * Real.log (Real.log N) ^ 2) := by
  obtain ⟨P, C, h⟩ := sum_gcdSumMean_sq_asymptotic
  refine ⟨P, C, ?_⟩
  simpa only [Function.comp_def, Nat.floor_natCast] using h.comp_tendsto tendsto_natCast_atTop_atTop
