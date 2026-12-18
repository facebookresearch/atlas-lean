/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.Exp3Regret

/-!
# Tests for the regret of Exp3 for adversarial bandits

Checks of Exp3 with learning rate `η` on concrete inputs:
* in the first round it draws each of the `k` arms with probability `1 / k`;
* after one round in which arm `i` paid the reward `r`, the cumulative estimated loss of arm `i`
  is `k (1 - r)` and that of every other arm is `0`;
* on the two-armed table of one round with rewards `1` and `0`, it draws each arm with probability
  `1/2`, so its regret is `1/2` for every `η`; the two bounds of the main theorem apply to this
  table, with `k = 2` and `n = 1`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.Exp3Regret

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- When all cumulative estimated losses are equal, as in the first round, each of the `k` arms
has probability `1 / k`. -/
theorem exp3HedgeProb_const {k : ℕ} [NeZero k] (η c : ℝ) (j : Fin k) :
    exp3HedgeProb η (fun _ ↦ c) j = 1 / k := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  simp only [exp3HedgeProb, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- In the first round, Exp3 draws each of the `k` arms with probability `1 / k`. -/
example {k : ℕ} [NeZero k] (η : ℝ) (h : Fin 0 → Fin k × ℝ) (j : Fin k) :
    (exp3Hedge η 0 h j).toReal = 1 / k := by
  rw [exp3Hedge, PMF.ofFintype_apply, ENNReal.toReal_ofReal (exp3HedgeProb_pos η _ j).le]
  exact exp3HedgeProb_const η 0 j

/-- After one round in which arm `i` paid the reward `r`, the cumulative estimated loss of arm `i`
is `k (1 - r)` and that of every other arm is `0`. -/
example {k : ℕ} [NeZero k] (η : ℝ) (i : Fin k) (r : ℝ) (j : Fin k) :
    exp3HedgeEst η 1 (fun _ ↦ (i, r)) j = if j = i then k * (1 - r) else 0 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  change (0 : ℝ) + (if j = i then (1 - r) / exp3HedgeProb η (fun _ ↦ (0 : ℝ)) j else 0) = _
  rw [exp3HedgeProb_const, zero_add]
  split_ifs <;> field_simp

/-- The table of one round with two arms, of rewards `1` and `0`. -/
def table : Fin 1 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0

theorem table_mem (t : Fin 1) (j : Fin 2) : table t j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold table
  split_ifs <;> norm_num

/-- On this table, Exp3 draws each arm with probability `1/2`, so its expected reward is `1/2`
while the first arm collects `1`: its regret is `1/2`, for every learning rate. -/
theorem regret_table (η : ℝ) : regret (exp3Hedge η) table = 1 / 2 := by
  have hp (h : Fin 0 → Fin 2 × ℝ) (j : Fin 2) : exp3HedgeProb η (exp3HedgeEst η 0 h) j = 1 / 2 :=
    (exp3HedgeProb_const (k := 2) η 0 j).trans (by norm_num)
  have hE : (actionLaw (exp3Hedge η) table).expect (fun a ↦ ∑ t, table t (a t)) = 1 / 2 := by
    rw [expect_actionLaw_succ, actionLaw_zero, PMF.expect_eq_sum, Fintype.sum_unique]
    simp only [PMF.pure_apply, expect_exp3Hedge, hp, Fin.sum_univ_one]
    simp [Fin.snoc, table]
  have hS : univ.sup' univ_nonempty (fun i ↦ ∑ t, table t i) = 1 := by
    refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) (le_sup'_of_le _ (mem_univ 0) (by simp [table]))
    fin_cases i <;> simp [table]
  rw [regret, hE, hS]
  norm_num

/-- The two bounds of the main theorem apply to this table, with `k = 2` arms and the horizon
`n = 1`. -/
example : regret (exp3Hedge (√(Real.log 2 / (1 * 2)))) table ≤ 2 * √(1 * 2 * Real.log 2) ∧
    regret (exp3Hedge (√(2 * Real.log 2 / (1 * 2)))) table ≤ √(2 * 1 * 2 * Real.log 2) := by
  exact_mod_cast regret_exp3Hedge_le (k := 2) (n := 1) le_rfl le_rfl table table_mem

/-- On this table, the regret `1/2` is below the first bound `2 √(2 log 2)`, as
`log 2 ≥ 1 - 1/2`. -/
example : regret (exp3Hedge (√(Real.log 2 / (1 * 2)))) table < 2 * √(1 * 2 * Real.log 2) := by
  rw [regret_table]
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this ⊢
    linarith
  have h1 : (1 : ℝ) ≤ √(1 * 2 * Real.log 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  calc (1 / 2 : ℝ) < 2 * 1 := by norm_num
    _ ≤ 2 * √(1 * 2 * Real.log 2) := by gcongr

#print axioms Cslib.MachineLearning.Bandit.Adversarial.regret_exp3Hedge_le

end CSLibExtTest.MachineLearning.Bandit.Exp3Regret
