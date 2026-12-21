/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GeneralizedPig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Roll, bank, overshoot and coupled-continuation checks -/

open MathlibExt.GameTheory.GeneralizedPig
open Finset

namespace MathlibExtTest.GeneralizedPig

private noncomputable def coin : Die 1 where
  bust := 1 / 2
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num [Fin.sum_univ_one]
  bust_pos := by norm_num
  bust_lt := by norm_num

private theorem coin_step (b : ℕ → ℝ) (k : ℕ) (c : Bool) (y : ℝ) :
    response coin b (k+1) c y =
      let R := (1-y)/2 + response coin b k true y / 2
      if c then max (b (k+1)) R else R := by
  rw [response.eq_2]
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero]
  cases c <;> simp [coin, div_eq_mul_inv, mul_comm]

-- At a deficit of two, the fair coin exposes the bank/roll corner at y = 1/2.
example (y : ℝ) : response coin (fun _ => 3 / 4) 2 false y =
    max (7 / 8 - y / 2) (1 - 3 * y / 4) := by
  rw [coin_step _ 1, coin_step _ 0, response.eq_1]
  simp only [Bool.false_eq_true, ite_false, ite_true, max_def]
  split_ifs <;> linarith

-- In particular a bust hands the turn to the opponent; with one point to go for each
-- player the coupled continuation pair is (2/3, 2/3), not (1/2, 1/2).
example : let F := response coin (fun _ => 0) 1 false
    ∀ x y : ℝ, (x = F y ∧ y = F x) ↔ x = 2 / 3 ∧ y = 2 / 3 := by
  intro F x y
  have eq z : F z = 1 - z / 2 := by
    change response coin _ 1 false z = _
    rw [coin_step _ 0, response.eq_1]
    simp; ring
  rw [eq, eq]
  constructor
  · rintro ⟨hx, hy⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; norm_num

-- A genuinely different die: positive scores are always two. Thus a deficit of either
-- one or two is covered by one success; covering a deficit of three needs two successes.
private noncomputable def jump : Die 2 where
  bust := 1 / 3
  mass j := if j = 0 then 0 else 2 / 3
  nonneg j := by fin_cases j <;> norm_num
  total := by norm_num [Fin.sum_univ_two]
  bust_pos := by norm_num
  bust_lt := by norm_num

private theorem risk_step (k : ℕ) : bustRisk jump (k+1) = 1/3 + 2/3 * bustRisk jump (k-1) := by
  rw [bustRisk.eq_2]
  norm_num [jump, Fin.sum_univ_two]

private theorem jump_risks :
    bustRisk jump 1 = 1 / 3 ∧ bustRisk jump 2 = 1 / 3 ∧ bustRisk jump 3 = 5 / 9 := by
  rw [risk_step 2, risk_step 1, risk_step 0]
  norm_num [bustRisk.eq_1]

example : HasDerivAt (response jump (fun _ => 3 / 4) 3 false) (-(5 / 9)) 0 := by
  rw [← jump_risks.2.2]
  exact hasDerivAt_response_zero jump _ _ (by intros; norm_num)

-- If banking at the intermediate gap already pays one, it need not be optimal to roll
-- near zero on the right. At y = 1 the first roll still risks bust even with that bank table.
example : response jump (fun _ => 1) 3 false 1 = 2 / 3 ∧
    response jump (fun _ => 1) 3 true 1 = 1 := by
  have R (k : ℕ) (c : Bool) : response jump (fun _ => 1) (k+1) c 1 =
      let v := 2/3 * response jump (fun _ => 1) (k-1) true 1
      if c then max 1 v else v := by
    rw [response.eq_2]; norm_num [jump, Fin.sum_univ_two]
  rw [R 2 false, R 2 true, R 0 true]
  norm_num [response.eq_1]

end MathlibExtTest.GeneralizedPig
