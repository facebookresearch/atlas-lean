/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.NumberTheory.RoundQuotientOddCount

/-! # Tests for the odd rounded-quotient asymptotics -/

open Filter MetaMathlibExt Topology

-- The rounded quotients at ten are 10, 5, 3, 3, 2, 2, 1, 1, 1, 1.
-- Compute the actual proportion exactly and enclose the predicted proportion independently.
example : (roundQuotientOddCount 10 : ℝ) / 10 = 7 / 10 ∧
    (11 : ℝ) / 20 < Real.pi / 2 - 1 ∧ Real.pi / 2 - 1 < 3 / 5 := by
  rw [roundQuotientOddCount_ten]
  exact ⟨by norm_num, by linarith [Real.pi_gt_d2], by linarith [Real.pi_lt_d2]⟩

-- The same enclosures put the absolute discrepancy at ten strictly between one and two.
example : 1 < |(roundQuotientOddCount 10 : ℝ) - (Real.pi / 2 - 1) * 10| ∧
    |(roundQuotientOddCount 10 : ℝ) - (Real.pi / 2 - 1) * 10| < 2 := by
  rw [roundQuotientOddCount_ten]
  norm_num only [Nat.cast_ofNat]
  have hlo : 1 < (7 : ℝ) - (Real.pi / 2 - 1) * 10 := by linarith [Real.pi_lt_d2]
  rw [abs_of_pos (by linarith)]
  exact ⟨hlo, by linarith [Real.pi_gt_d2]⟩

example : Tendsto (fun n : ℕ => (roundQuotientOddCount n : ℝ) / n) atTop
    (𝓝 (Real.pi / 2 - 1)) :=
  roundQuotientOddCount_asymptotic.2
