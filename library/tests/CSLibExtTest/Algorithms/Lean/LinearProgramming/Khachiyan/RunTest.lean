/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.LinearProgramming.Khachiyan.Run
import Mathlib.Tactic.NormNum

namespace CSLibExtTest.Algorithms.Lean.LinearProgramming.Khachiyan.RunTest

open Cslib.Algorithms.Lean.LinearProgramming.Khachiyan

/-! Parameters of a small instance: two rows in dimension `d = 3` with entries below `2 ^ 3`. -/

example : boundExp 3 2 3 = 140 := by decide
example : radiusExp 3 2 3 = 35 := by decide
example : iterCount 3 2 3 = 12672 := by decide

/-! Every state of the loop stays in its box, whatever the input. -/

example (A : List (List ℤ)) (b : List ℤ) (k : ℕ) :
    StateInBox 3 (pow2 (boxExp 3 2 3 + precision 3 2 3))
      ((step 3 (precision 3 2 3) (slackExp 3 2 3) (pow2 (boxExp 3 2 3 + precision 3 2 3)) A b)^[k]
        (initState 3 (2 * boundExp 3 2 3 + precision 3 2 3))) :=
  ellipsoidDecide_state_bound A b 3 2 3 k

example (d m β : ℕ) : iterCount d m β ≤ 232 * (d + m + β + 1) ^ 4 := iterCount_le d m β

/-! The run accepts the system `x₀ ≤ -5`, `-x₀ ≤ 5` (padded to dimension `3`), which has the
solution `(-5, 0, 0)`. -/

example : ellipsoidDecide [[1, 0, 0], [-1, 0, 0]] [-5, 5] 3 2 3 = true := by
  apply ellipsoidDecide_complete (d := 3) (m := 2) (z := ![-5, 0, 0]) (by norm_num) rfl
  · intro r hr j hj
    interval_cases r <;> interval_cases j <;> decide
  · intro r hr
    interval_cases r <;> simp [Fin.sum_univ_three]
  · have hz : (![-5, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![-5, 0, 0] = 25 := by
      simp [dotProduct, Fin.sum_univ_three]; norm_num
    rw [hz, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have : (6 : ℝ) ≤ 2 ^ 3 := by norm_num
    calc (5 : ℝ) + 1 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ boundExp 3 2 3 := pow_le_pow_right₀ (by norm_num) (by decide)

/-! Acceptance certifies a centre that satisfies the relaxed system. -/

example (A : List (List ℤ)) (b : List ℤ) (d m β : ℕ) (h : ellipsoidDecide A b d m β = true) :
    ∃ u, Satisfies d (precision d m β) (slackExp d m β) A b u :=
  ellipsoidDecide_sound h

end CSLibExtTest.Algorithms.Lean.LinearProgramming.Khachiyan.RunTest
