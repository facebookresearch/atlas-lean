/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.GcdSumMoments.High.Shift

open Finset MetaMathlibExt
open scoped ComplexConjugate

example (u : ℕ → ℂ) :
    ‖u 2 + u 3‖ ^ 2 * 2 ≤ 8 * (‖u 2 * conj (u 2) + u 3 * conj (u 3)‖ +
      ‖u 2 * conj (u 3)‖) := by
  have h := norm_sum_Ico_sq_mul_le_correlations (M := 2) (B := 4) (H := 2)
    (by decide) (by decide) (by decide) u
  norm_num [sum_range_succ, show Ico 2 4 = ({2, 3} : Finset ℕ) by decide,
    show Ico 2 3 = ({2} : Finset ℕ) by decide] at h
  simpa using h

example {M : ℕ} (hM : 1 ≤ M) (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) :
    ‖∑ n ∈ Ico M (M + 1), u n‖ ^ 2 * M ≤ 8 * (M : ℝ) ^ 2 := by
  have h := norm_sum_Ico_sq_le_of_lag_bounds (M := M) (B := M + 1) (A := 0) (D := 0)
    (by omega) (by exact_mod_cast hM : 1 ≤ (M : ℝ)) le_rfl le_rfl le_rfl u (fun n _ => hu n)
    (fun j hj _ => by simp [Ico_eq_empty_of_le (show M + 1 - j ≤ M by omega)])
  simpa using h
