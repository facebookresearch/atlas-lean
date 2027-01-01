/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHitting
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for the hitting probabilities of the jump chain

The walk on `{0, 1, 2}` that leaves `1` at rate `1` to each side and is absorbed at `0` and `2`:
its backward equation at `1`, and the value `1` on the target.
-/

namespace CtmcJumpHittingTest

open Finset ProbabilityTheory
open scoped NNReal

/-- The rate matrix of the walk. -/
def Q : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, -2, 1; 0, 0, 0]

theorem isRateMatrix_Q : IsRateMatrix Q where
  nonneg_of_ne i j h := by fin_cases i <;> fin_cases j <;> simp_all [Q]
  sum_row i := by fin_cases i <;> norm_num [Q, Fin.sum_univ_three]

/-- On the target the hitting probability is `1`. -/
example : ctmcJumpHitProb isRateMatrix_Q {2} 2 = 1 := ctmcJumpHitProb_of_mem _ rfl

/-- The hitting probability of `2` from `1` is the mean of those from `0` and `2`. -/
example : 2 * ctmcJumpHitProb isRateMatrix_Q {2} 1 =
    ctmcJumpHitProb isRateMatrix_Q {2} 0 + 1 := by
  have h := sum_mul_ctmcJumpHitProb_eq_zero isRateMatrix_Q (T := {2}) (i := 1) (by simp)
  have h2 := ctmcJumpHitProb_of_mem isRateMatrix_Q (T := {2}) (i := 2) rfl
  have h0 : Q 1 0 = 1 ∧ Q 1 2 = 1 := by simp [Q]
  rw [Fin.sum_univ_three, h2, h0.1, h0.2] at h
  linarith

/-- The path is in the target at a positive time at least as often. -/
example : ctmcJumpHitProb isRateMatrix_Q {2} 1 ≤ (ctmcInputMeasure isRateMatrix_Q).real
    {ω | ∃ t : ℝ≥0, 0 < t ∧ ctmcPath Q 1 ω t ∈ ({2} : Set (Fin 3))} :=
  ctmcJumpHitProb_le_real_path _ _ _

end CtmcJumpHittingTest
