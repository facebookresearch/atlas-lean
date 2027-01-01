/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.ZudilinWellPoised
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum.Basic

/-! # Tests for Zudilin's well-poised derivative linear forms -/

namespace MathlibExtTest.NumberTheory.LSeries.ZudilinWellPoised

open _root_.ZudilinWellPoised

-- With `h₀ = 7` and `h_j = 2`: `m₀ = max {1, 3} = 3` and `m_j = max {3, 7 - 2 - 2} = 3`.
example : lcmIndexZero 1 7 (fun _ => 2) = 3 := rfl

example : lcmIndex 1 7 (fun _ => 2) 4 = 3 := rfl

-- The floor sum at `k = 3`, `p = 3` for `q = 5`, `r = 1`, `h₀ = 7`, `h_j = 2`: the term `j = 1`
-- is `0 + 1 - 0 - 0 - 0 = 1` and each of the four terms `j = 2, …, 5` is `1 - 0 - 0 = 1`.
example : cancellationExponent 5 1 7 (fun _ => 2) 3 3 = 5 := by
  simp only [cancellationExponent, Int.floor_div_natCast, Int.floor_intCast]
  decide

-- At `k = 2` the floor sum vanishes: `0 + 1 - 0 - 1 - 0 = 0` and `1 - 0 - 1 = 0`.
example : cancellationExponent 5 1 7 (fun _ => 2) 2 3 = 0 := by
  simp only [cancellationExponent, Int.floor_div_natCast, Int.floor_intCast]
  decide

-- The minimum over `2 ≤ k ≤ 5` is at most the value `0` at `k = 2`.
example : minCancellationExponent 5 1 7 (fun _ => 2) 3 ≤ 0 := by
  refine (ciInf_le (Set.finite_range _).bddBelow ⟨2, by decide⟩).trans_eq ?_
  simp only [cancellationExponent, Int.floor_div_natCast, Int.floor_intCast]
  decide

-- For `q = 5`, `r = 1`, `h₀ = 3` and `h_j = 1`, `R(t) = (3 + 2t) / ((t + 1) (t + 2))⁴`, so
-- `R(0) = 3 / 16`.
example : ratFun 5 1 3 (fun _ => 1) 0 = 3 / 16 := by
  simp [ratFun, ascPochhammer_succ_eval]
  norm_num

-- With `h₀ = 3` and `h_j = 1`, `m_{q-r} = 1`, so no prime lies in `(√3, 1]` and `Φ = 1`.
example : cancellationFactor 5 1 3 (fun _ => 1) = 1 := by
  simp [cancellationFactor, lcmIndex, lcmIndexZero, Finset.filter_singleton, Nat.not_prime_one]

end MathlibExtTest.NumberTheory.LSeries.ZudilinWellPoised
