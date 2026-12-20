/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.DavenportSchinzelOrderThree
import Mathlib.Tactic.NormNum

/-!
# Tests for the upper bound on Davenport–Schinzel sequences of order three

* The bound at $n = 1$, $2$ and $4$: $\lambda_3(1) \le 2$, $\lambda_3(2) \le 8$ and
  $\lambda_3(4) \le 24$.
* The sequence $0, 1, 0, 1$ over two symbols is of order three, and appending $0$ breaks it, so
  $4 \le \lambda_3(2) \le 8$.
-/

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

example : (extremalLength 1 3 : ℝ) ≤ 2 := by
  have h := extremalLength_three_le (n := 1) le_rfl
  rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, Real.logb_one] at h
  linarith

example : (extremalLength 2 3 : ℝ) ≤ 8 := by
  have h := extremalLength_three_le (n := 2) (by omega)
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two] at h
  linarith

example : (extremalLength 4 3 : ℝ) ≤ 24 := by
  have h := extremalLength_three_le (n := 4) (by omega)
  have hlog : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, hlog] at h
  linarith

-- Kernel computation checks both ordered pairs of symbols against the pattern `a, b, a, b, a`.
example : IsDavenportSchinzel 3 ([0, 1, 0, 1] : List (Fin 2)) := by
  unfold IsDavenportSchinzel
  decide

example : ¬ IsDavenportSchinzel 3 ([0, 1, 0, 1, 0] : List (Fin 2)) := by
  unfold IsDavenportSchinzel
  decide

/-- The sequence $0, 1, 0, 1$ and the bound give $4 \le \lambda_3(2) \le 8$. -/
example : 4 ≤ extremalLength 2 3 ∧ (extremalLength 2 3 : ℝ) ≤ 8 := by
  refine ⟨(isGreatest_extremalLength (n := 2) (s := 3) (by omega) (by omega)).2
    ⟨[0, 1, 0, 1], by unfold IsDavenportSchinzel; decide, rfl⟩, ?_⟩
  have h := extremalLength_three_le (n := 2) (by omega)
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two] at h
  linarith

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
