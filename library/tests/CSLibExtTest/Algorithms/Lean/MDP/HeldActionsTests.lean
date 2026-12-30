/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.HeldActions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for held actions

* One step: holding each action for one step gives the optimal value, here on the circle with
  `γ = 1/2`.
* One action: holding it for any positive number of steps loses nothing.
* Discount zero: holding actions loses nothing when `γ = 0`.
* The circle of six states with `γ = 1/2`: from the state `0`, the optimal value and the value of
  deciding every `3` steps are `2`, the value of deciding every `2` steps is `118/63`, and every
  `6` steps `16/9`; from the state `1`, the value of deciding every `3` steps is `12/7` and every
  `2` steps `124/63`.

The two circle tests are closed; `one_action` and `no_discount` assume stochastic transitions and
`k ≥ 1`, and `one_action` assumes `0 ≤ γ < 1`.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.HeldActions

namespace CSLibExtTest.Algorithms.Lean.MDP.HeldActions

/-! ### One step, one action, no discount -/

/-- **One step.** On the circle with `γ = 1/2`, holding each action for one step gives the optimal
value. -/
theorem one_step :
    heldValue circle (1 / 2) circle_stochastic (by norm_num) (by norm_num) 1 one_ne_zero =
      optimalValue circle (1 / 2) circle_stochastic (by norm_num) (by norm_num) :=
  (deciding_more_often circle_stochastic (by norm_num) (by norm_num) one_ne_zero).2.2.1

/-- **One action.** With a single action, holding it for `k ≥ 1` steps gives the optimal value. -/
theorem one_action {S : Type*} [Fintype S] [DecidableEq S] {M : MDP S (Fin 1) ℝ}
    (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk : k ≠ 0) :
    heldValue M γ hM hγ0 hγ1 k hk = optimalValue M γ hM hγ0 hγ1 := by
  refine (held_value_loss hM hγ0 hγ1 hk).2 fun s => ⟨0, ?_⟩
  -- with one action, its Bellman operator is the optimality operator
  have hT : policyBellman M γ (fun _ => 0) (optimalValue M γ hM hγ0 hγ1) =
      optimalValue M γ hM hγ0 hγ1 := by
    conv_rhs => rw [← bellman_optimalValue hM hγ0 hγ1]
    funext s
    simp only [policyBellman, bellman]
    exact (le_antisymm (le_sup' _ (mem_univ 0)) (sup'_le _ _ fun a _ => by
      rw [Subsingleton.elim a 0]))
  rw [Function.iterate_fixed hT]

/-- **Discount zero.** With `γ = 0`, holding actions for `k ≥ 1` steps gives the optimal value. -/
theorem no_discount {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {k : ℕ} (hk : k ≠ 0) :
    heldValue M 0 hM le_rfl zero_lt_one k hk = optimalValue M 0 hM le_rfl zero_lt_one := by
  refine (held_value_loss hM le_rfl zero_lt_one hk).2 fun s => ?_
  -- an action of largest reward
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' univ_nonempty fun a => M.reward s a
  refine ⟨a, ?_⟩
  have hopt : optimalValue M 0 hM le_rfl zero_lt_one s = M.reward s a := by
    rw [← congrFun (bellman_optimalValue hM le_rfl zero_lt_one) s, ← ha]
    simp only [bellman]
    congr 1
    funext b
    simp [qValue]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Function.iterate_succ_apply', hopt]
  simp [policyBellman, qValue]

/-! ### The circle -/

/-- **The circle with `γ = 1/2`.** From the state `0`, the optimal value and the value of deciding
every `3` steps are `2`, the value of deciding every `2` steps is `118/63`, and the value of
deciding every `6` steps is `16/9`; from the state `1`, the value of deciding every `3` steps is
`12/7` and the value of deciding every `2` steps is `124/63`. -/
theorem circle_half :
    optimalValue circle (1 / 2) circle_stochastic (by norm_num) (by norm_num) 0 = 2 ∧
      heldValue circle (1 / 2) circle_stochastic (by norm_num) (by norm_num) 3 (by norm_num) 0 =
        2 ∧
      heldValue circle (1 / 2) circle_stochastic (by norm_num) (by norm_num) 2 (by norm_num) 0 =
        118 / 63 ∧
      heldValue circle (1 / 2) circle_stochastic (by norm_num) (by norm_num) 6 (by norm_num) 0 =
        16 / 9 ∧
      heldValue circle (1 / 2) circle_stochastic (by norm_num) (by norm_num) 3 (by norm_num) 1 =
        12 / 7 ∧
      heldValue circle (1 / 2) circle_stochastic (by norm_num) (by norm_num) 2 (by norm_num) 1 =
        124 / 63 := by
  obtain ⟨h1, h3, h2, h6, -, h31, h21, -⟩ :=
    more_often_can_be_worse (γ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h3]; norm_num
  · rw [h2]; norm_num
  · rw [h6]; norm_num
  · rw [h31]; norm_num
  · rw [h21]; norm_num

end CSLibExtTest.Algorithms.Lean.MDP.HeldActions
