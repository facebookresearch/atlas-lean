/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.MechanismDesign.TwoGoodPrices
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two binary posted-price markets

For each of the two i.i.d. laws, the examples compare against all nonnegative separate and
bundle prices. Source: Hart and Nisan, *Approximate Revenue Maximization with Multiple Items*,
arXiv:1204.1846v2, §1. Signed weights of total one show why these totals need not be expected
revenues. A final example fixes both marginals and compares the price-two bundle revenue in a
diagonal and an off-diagonal joint law.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.TwoGoodPrices

open MathlibExt.GameTheory.MechanismDesign.TwoGoodPrices
open MathlibExt.GameTheory.MechanismDesign.FiniteMonopolyRevenue

noncomputable section

private def fair (_ _ : Fin 2) : ℝ := 1 / 4
private def low (i : Fin 2) : ℝ := if i = 0 then 0 else 1
private def high (i : Fin 2) : ℝ := if i = 0 then 1 else 2

private theorem binary_scalar_low (p : ℝ) : postedPayment p 0 + postedPayment p 1 ≤ 1 := by
  unfold postedPayment
  split_ifs <;> linarith

private theorem binary_scalar_high (p : ℝ) : postedPayment p 1 + postedPayment p 2 ≤ 2 := by
  unfold postedPayment
  split_ifs <;> linarith

example : (∑ x, ∑ y, fair x y) = 1 := by norm_num [Fin.sum_univ_two, fair]

example : IsGreatest (separateRevenues fair low low) 1 := by
  constructor
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    norm_num [separate, Fin.sum_univ_two, fair, low, postedPayment]
  · rintro _ ⟨p, q, _, _, rfl⟩
    norm_num [separate_eq_marginal_sum, Fin.sum_univ_two, fair, low]
    linarith [binary_scalar_low p, binary_scalar_low q]

example : IsGreatest (separateRevenues fair high high) 2 := by
  constructor
  · refine ⟨2, 2, by norm_num, by norm_num, ?_⟩
    norm_num [separate, Fin.sum_univ_two, fair, high, postedPayment]
  · rintro _ ⟨p, q, _, _, rfl⟩
    norm_num [separate_eq_marginal_sum, Fin.sum_univ_two, fair, high]
    linarith [binary_scalar_high p, binary_scalar_high q]

example : IsGreatest (bundleRevenues fair high high) (9 / 4) := by
  constructor
  · refine ⟨3, by norm_num, ?_⟩
    norm_num [bundled, Fin.sum_univ_two, fair, high, postedPayment]
  · rintro _ ⟨p, _, rfl⟩
    norm_num [bundled, Fin.sum_univ_two, fair, high]
    unfold postedPayment
    split_ifs <;> linarith

example : IsGreatest (bundleRevenues fair low low) (3 / 4) := by
  constructor
  · refine ⟨1, by norm_num, ?_⟩
    norm_num [bundled, Fin.sum_univ_two, fair, low, postedPayment]
  · rintro _ ⟨p, _, rfl⟩
    norm_num [bundled, Fin.sum_univ_two, fair, low]
    unfold postedPayment
    split_ifs <;> linarith

-- Total weight one is not enough for an expectation: a negative weight can make both
-- weighted totals negative even though the prices and the receipts at each report are nonnegative.
private def signedWeights (x y : Fin 2) : ℝ :=
  if x = 0 ∧ y = 0 then 2 else if x = 1 ∧ y = 1 then -1 else 0

example : (∑ x, ∑ y, signedWeights x y) = 1 ∧
    separate signedWeights low low 1 1 = -2 ∧ bundled signedWeights low low 2 = -2 := by
  norm_num [separate, bundled, Fin.sum_univ_two, signedWeights, low, postedPayment]

private def diagonal (x y : Fin 2) : ℝ := if x = y then 1 / 2 else 0
private def offDiagonal (x y : Fin 2) : ℝ := if x = y then 0 else 1 / 2

-- Rearranging the same two marginals preserves each separate-price revenue, not just its optimum.
example (p q : ℝ) : separate diagonal low low p q = separate offDiagonal low low p q := by
  apply separate_eq_of_marginals
  · intro x
    fin_cases x <;> norm_num [Fin.sum_univ_two, diagonal, offDiagonal]
  · intro y
    fin_cases y <;> norm_num [Fin.sum_univ_two, diagonal, offDiagonal]

-- The same rearrangement changes the bundle tail at price 2.
example : bundled diagonal low low 2 = 1 ∧ bundled offDiagonal low low 2 = 0 := by
  norm_num [bundled, Fin.sum_univ_two, low, diagonal, offDiagonal, postedPayment]

end

end MathlibExtTest.GameTheory.MechanismDesign.TwoGoodPrices
