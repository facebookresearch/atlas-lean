/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SmallerDiscountPlanning

/-! # Tests for `CSLibExt.Algorithms.Lean.MDP.SmallerDiscountPlanning` -/

namespace CSLibExtTest.Algorithms.Lean.MDP.SmallerDiscountPlanning

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.SmallerDiscountPlanning

-- Test section: with `β = 1/2`, `γ = 9/10` and `δ = 0` the classical bound is `8`, and the policy
-- in the process with two branches and `T = 0` loses exactly `8`.
example : discountGap (1 / 2) (9 / 10) 0 = 8 := by
  rw [(discountGap_eq_and_twoBranch_loss (by norm_num) (by norm_num) (by norm_num)).1.2]
  norm_num

example : optimalValue (twoBranchMDP (1 / 2) 0 0) (9 / 10) (twoBranchMDP_stochastic _ _ _)
      (by norm_num) (by norm_num) (false, 0) -
    stochValue (twoBranchMDP (1 / 2) 0 0) (9 / 10) (twoBranchMDP_stochastic _ _ _)
      (by norm_num) (by norm_num) (ofDet fun _ => false) (false, 0) = 8 := by
  have h := discountGap_eq_and_twoBranch_loss (β := 1 / 2) (γ := 9 / 10) (by norm_num)
    (by norm_num) (by norm_num)
  rw [(h.2.2.1 0 0 le_rfl (by norm_num) (by norm_num)).2.2.2.1, h.1.2]
  norm_num

-- Test section: with `β = 4/5`, `γ = 9/10` and `δ = 0` the half-life is `T = 3`, and the exact
-- worst loss `S_3 = 56437/12800 ≈ 4.409` is below the classical bound `S_0 = 5`.
example : (4 / 5 : ℝ) ^ (3 + 1) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ (4 / 5) ^ 3 := by norm_num

example : discountGap (4 / 5) (9 / 10) 3 = 56437 / 12800 ∧ discountGap (4 / 5) (9 / 10) 0 = 5 ∧
    discountGap (4 / 5) (9 / 10) 3 < discountGap (4 / 5) (9 / 10) 0 := by
  have h := discountGap_eq_and_twoBranch_loss (β := 4 / 5) (γ := 9 / 10) (by norm_num)
    (by norm_num) (by norm_num)
  rw [h.1.1, h.1.1]
  norm_num

example : ∀ T : ℕ, discountGap (4 / 5) (9 / 10) 3 ≤ discountGap (4 / 5) (9 / 10) T := by
  have h := ((discountGap_eq_and_twoBranch_loss (β := 4 / 5) (γ := 9 / 10) (by norm_num)
    (by norm_num) (by norm_num)).2.2.1 0 3 le_rfl (by norm_num) (by norm_num)).2.2.2.2
  simpa using h

-- Test section: with `β = 4/5`, `γ = 9/10` and `δ = 1/2`, `T = 2` qualifies, the switch payment
-- is `e = -13/32`, and the worst loss is `S_2 + (9/8)^2 / 2 = 3239/640 = 81/16 - 1/640`, attained.
example : switchGap (4 / 5) (1 / 2) 2 = -13 / 32 := by
  norm_num [switchGap]

example : optimalValue (twoBranchMDP (4 / 5) (1 / 2) 2) (9 / 10) (twoBranchMDP_stochastic _ _ _)
      (by norm_num) (by norm_num) (false, 0) -
    stochValue (twoBranchMDP (4 / 5) (1 / 2) 2) (9 / 10) (twoBranchMDP_stochastic _ _ _)
      (by norm_num) (by norm_num) (ofDet fun _ => false) (false, 0) = 3239 / 640 := by
  have h := discountGap_eq_and_twoBranch_loss (β := 4 / 5) (γ := 9 / 10) (by norm_num)
    (by norm_num) (by norm_num)
  rw [(h.2.2.1 (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num)).2.2.2.1, h.1.1]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.SmallerDiscountPlanning
