/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.OnePolicyForManyRewards

/-!
# Tests for one policy for several rewards

* One task (the process with one state and one paying action): the value of the game of the shares
  is `1`, and some mixture gets the optimum.
* Three tasks with one state and three actions, each paying only in its own task: every mixture and
  every history-dependent randomized policy that sees only states and its own actions gets at most
  `1/3` of the optimum of some task. The bound for mixtures also follows from the weights `1/3` on
  the tasks.
* The weights `1/2`, `1/3`, `1/6` on the three optimal policies give exactly these shares.
* Weights `1/2`, `1/2`, `0`: the first theorem promises a half in two tasks and nothing in the
  third.
* Shares `1/2`, `1/3`, `0` and `1/2`, `1/3`, `1/6` can be promised for nonnegative rewards. In the
  three-action example with distinct paying actions, no mixture or reward-blind history policy can
  promise `1/2` in all three tasks.
* The loss bound for rewards of any sign is attained with three tasks and uniform weights.
* Discount `0`: the values of a mixture in the three tasks sum to `1`.
* A task without rewards has the optimum `0`, and its ratio is `0` by the convention `x / 0 = 0`.
* Two tasks with a compromise: the value of the game of the shares is `3/4`.
-/

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.OnePolicyForManyRewards
open Finset

namespace CSLibExtTest.Algorithms.Lean.MDP.OnePolicyForManyRewards

variable {γ : ℝ}

/-- The value of one deterministic stationary policy in the tasks of one state. -/
private theorem policyValue_unitTask {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k : κ) (σ : Unit → κ) :
    policyValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 σ () =
      (if σ () = k then 1 else 0) / (1 - γ) := by
  have h := (mixValue_unitTask hγ0 hγ1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ σ) k).1
  simp only [mixValue, Fintype.sum_unique, one_mul] at h
  rw [h]
  by_cases hk : σ () = k <;> simp [hk, Finset.filter_true_of_mem, Finset.filter_false_of_mem]

/-! ### One task -/

-- With one task, the value of the game of the shares is `1`, and the mixture of the theorem gets
-- the optimum.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ p : (Unit → Unit) → ℝ, (∀ σ, 0 ≤ p σ) ∧ ∑ σ, p σ = 1 ∧
      mixValue (unitTask ()) γ (stochastic_unitTask ()) hγ0 hγ1 p id () =
        optimalValue (unitTask ()) γ (stochastic_unitTask ()) hγ0 hγ1 () := by
  have hV : ∀ k : Unit, optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () =
      1 / (1 - γ) := fun k ↦
    (mixValue_unitTask hγ0 hγ1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ k) k).2
  have hpos : 0 < 1 / (1 - γ) := by have : 0 < 1 - γ := by linarith
                                    positivity
  obtain ⟨p, lam, v, hp0, hp1, -, -, hcol, -, hlo, hhi⟩ := exists_saddle_share
    (M := fun k : Unit ↦ unitTask k) (fun k ↦ stochastic_unitTask k) hγ0 hγ1
    (fun k s a ↦ by simp only [unitTask]; split_ifs <;> norm_num) () (fun k ↦ hV k ▸ hpos)
  have hv : v = 1 := by
    simp only [Fintype.card_unit, Nat.cast_one, div_one] at hlo
    linarith
  refine ⟨p, hp0, hp1, ?_⟩
  have h := hcol ()
  rw [hv, le_div_iff₀ (hV () ▸ hpos), one_mul] at h
  refine le_antisymm (le_of_eq ?_) h
  have hσ : ∀ σ : Unit → Unit, σ () = () := fun _ ↦ rfl
  simp only [mixValue, id, policyValue_unitTask, hσ, ite_true, hV]
  rw [← Finset.sum_mul, hp1, one_mul]

/-! ### Three tasks with one paying action each -/

-- Every mixture gets at most `1/3` of the optimum of some task.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {J : Type} [Fintype J] {w : J → ℝ} (hw1 : ∑ j, w j = 1)
    (π : J → Unit → Fin 3) :
    ∃ k, mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 w π () ≤
      1 / 3 * (1 / (1 - γ)) := by
  obtain ⟨k, hk⟩ := exists_mixValue_unitTask_le hγ0 hγ1 hw1 π
  refine ⟨k, hk.trans (le_of_eq ?_)⟩
  rw [(mixValue_unitTask hγ0 hγ1 w π k).2, Fintype.card_fin]
  ring

-- Every history-dependent randomized policy that sees the states and its own actions, but not the
-- rewards, gets at most `1/3` of the optimum of some task.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : HistoryPolicy fun _ : Unit ↦ (Set.univ : Set (Fin 3))) :
    ∃ k, HistoryPolicy.discountedValue (unitTask k) (stochastic_unitTask k) π () γ ≤
      1 / 3 * (1 / (1 - γ)) := by
  obtain ⟨k, hk⟩ := exists_discountedValue_unitTask_le hγ0 hγ1 π
  refine ⟨k, hk.trans (le_of_eq ?_)⟩
  rw [(mixValue_unitTask hγ0 hγ1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ k) k).2, Fintype.card_fin]
  ring

-- The weights `1/2`, `1/3`, `1/6` on the three optimal policies give exactly these shares, so the
-- share of the first theorem is attained.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k : Fin 3) :
    mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ)
        (fun j _ ↦ j) () =
      (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ) k *
        optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () := by
  rw [(mixValue_unitTask hγ0 hγ1 (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ) (fun j _ ↦ j) k).1,
    (mixValue_unitTask hγ0 hγ1 (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ) (fun j _ ↦ j) k).2]
  simp only [Finset.filter_eq', mem_univ, ite_true, sum_singleton]
  ring

-- With the weights `1/3` on the tasks every deterministic policy has the weighted ratio `1/3`, so
-- every mixture with probabilities has a task in which its ratio is at most `1/3`.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {J : Type} [Fintype J] {w : J → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (π : J → Unit → Fin 3) :
    ∃ k, mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 w π () /
      optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () ≤ 1 / 3 := by
  have h1 : 0 < 1 - γ := by linarith
  refine exists_share_le (M := fun j : Fin 3 ↦ unitTask j) (fun j ↦ stochastic_unitTask j) hγ0 hγ1
    (lam := fun _ ↦ 1 / 3) (fun _ ↦ by norm_num) (by norm_num) () (fun σ ↦ ?_) hw0 hw1 π
  have hV : ∀ k : Fin 3, optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () =
      1 / (1 - γ) := fun k ↦
    (mixValue_unitTask hγ0 hγ1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ k) k).2
  simp only [policyValue_unitTask, hV, div_div_div_cancel_right₀ h1.ne', div_one]
  generalize σ () = a
  fin_cases a <;> norm_num [Fin.sum_univ_three]

/-- The action `j` is optimal for the task `j`. -/
private theorem optimal_unitTask (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (j : Fin 3) :
    policyValue (unitTask j) γ (stochastic_unitTask j) hγ0 hγ1 (fun _ ↦ j) =
      optimalValue (unitTask j) γ (stochastic_unitTask j) hγ0 hγ1 := by
  funext u
  rw [policyValue_unitTask, (mixValue_unitTask hγ0 hγ1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ j) j).2]
  simp

/-- The rewards of the tasks with one paying action are nonnegative. -/
private theorem reward_unitTask_nonneg (k : Fin 3) (s : Unit) (a : Fin 3) :
    0 ≤ (unitTask k).reward s a := by
  simp only [unitTask]
  split_ifs <;> norm_num

-- With the weights `1/2`, `1/2`, `0` on the optimal policies the first theorem promises half of the
-- optimum in the first two tasks and nothing in the third.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k : Fin 3) :
    (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k *
        optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () ≤
      mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ)
        (fun j _ ↦ j) () :=
  mul_optimalValue_le_mixValue (M := fun j : Fin 3 ↦ unitTask j) (fun j ↦ stochastic_unitTask j)
    hγ0 hγ1 reward_unitTask_nonneg (fun j ↦ by fin_cases j <;> norm_num)
    (optimal_unitTask hγ0 hγ1) k ()

-- The shares `1/2`, `1/3`, `0` with a sum below one can be promised.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (w : Fin 3 → ℝ) (π : Fin 3 → Unit → Fin 3), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      ∀ k s, (![1 / 2, 1 / 3, 0] : Fin 3 → ℝ) k *
        optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 s ≤
          mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 w π s :=
  exists_mul_le_mixValue (M := fun j : Fin 3 ↦ unitTask j) (fun j ↦ stochastic_unitTask j) hγ0 hγ1
    reward_unitTask_nonneg (fun j ↦ by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_three])

-- So can the shares `1/2`, `1/3`, `1/6` with the sum one.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (w : Fin 3 → ℝ) (π : Fin 3 → Unit → Fin 3), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      ∀ k s, (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ) k *
        optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 s ≤
          mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 w π s :=
  exists_mul_le_mixValue (M := fun j : Fin 3 ↦ unitTask j) (fun j ↦ stochastic_unitTask j) hγ0 hγ1
    reward_unitTask_nonneg (fun j ↦ by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_three])

-- The shares `1/2`, `1/2`, `1/2` cannot be promised by any mixture ...
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {J : Type} [Fintype J] {w : J → ℝ} (hw1 : ∑ j, w j = 1)
    (π : J → Unit → Fin 3) :
    ∃ k, mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 w π () <
      1 / 2 * optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () :=
  exists_mixValue_unitTask_lt hγ0 hγ1 (c := fun _ ↦ 1 / 2) (by norm_num) hw1 π

-- ... or by any history-dependent randomized policy that does not see the rewards.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : HistoryPolicy fun _ : Unit ↦ (Set.univ : Set (Fin 3))) :
    ∃ k, HistoryPolicy.discountedValue (unitTask k) (stochastic_unitTask k) π () γ <
      1 / 2 * optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () :=
  exists_discountedValue_unitTask_lt hγ0 hγ1 (c := fun _ ↦ 1 / 2) (by norm_num) π

-- With the discount `0` the values of a mixture in the three tasks sum to `1`.
example (w : Fin 3 → ℝ) (hw1 : ∑ j, w j = 1) :
    ∑ k, mixValue (unitTask k) 0 (stochastic_unitTask k) le_rfl one_pos w (fun j _ ↦ j) () = 1 := by
  have h : ∀ k : Fin 3, mixValue (unitTask k) 0 (stochastic_unitTask k) le_rfl one_pos w
      (fun j _ ↦ j) () = w k := fun k ↦ by
    rw [(mixValue_unitTask le_rfl one_pos w (fun j _ ↦ j) k).1]
    simp [Finset.filter_eq']
  simp only [h, hw1]

/-- One state, one action, no reward. -/
private noncomputable def noReward : MDP Unit Unit ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

/-- The process without rewards has transition probabilities. -/
private theorem stochastic_noReward : noReward.Stochastic :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [noReward]⟩

-- A task without rewards has the optimum `0`, and the ratio of a policy's value to it is `0`.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : Unit → Unit) :
    optimalValue noReward γ stochastic_noReward hγ0 hγ1 () = 0 ∧
      policyValue noReward γ stochastic_noReward hγ0 hγ1 σ () /
        optimalValue noReward γ stochastic_noReward hγ0 hγ1 () = 0 := by
  have h : optimalValue noReward γ stochastic_noReward hγ0 hγ1 = 0 :=
    (eq_optimalValue_of_bellman_eq stochastic_noReward hγ0 hγ1 (V := 0) (by
      funext u
      simp [bellman, qValue, noReward])).symm
  rw [h]
  simp

-- With uniform weights the loss in every task is `(1 - 1/3)` times the optimum minus the least
-- value `0`, the bound of the theorem for rewards of any sign.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k : Fin 3) :
    (∀ σ : Unit → Fin 3, 0 ≤ policyValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 σ ()) ∧
    (∃ σ : Unit → Fin 3, policyValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 σ () = 0) ∧
    optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () -
        mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 (fun _ ↦ 1 / 3) (fun j _ ↦ j) () =
      (1 - 1 / 3) * (optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () - 0) ∧
    optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () -
        mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 (fun _ ↦ 1 / 3) (fun j _ ↦ j) () ≤
      (1 - 1 / 3) * (optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () - 0) := by
  have h1 : 0 < 1 - γ := by linarith
  have hnn : ∀ σ : Unit → Fin 3,
      0 ≤ policyValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 σ () := fun σ ↦ by
    rw [policyValue_unitTask]
    split_ifs <;> positivity
  have hopt : ∀ j : Fin 3, policyValue (unitTask j) γ (stochastic_unitTask j) hγ0 hγ1 (fun _ ↦ j) =
      optimalValue (unitTask j) γ (stochastic_unitTask j) hγ0 hγ1 := fun j ↦ by
    funext u
    rw [policyValue_unitTask, (mixValue_unitTask hγ0 hγ1 (fun _ : Unit ↦ (1 : ℝ))
      (fun _ _ ↦ j) j).2]
    simp
  refine ⟨hnn, ⟨fun _ ↦ k + 1, ?_⟩, ?_, optimalValue_sub_mixValue_le
    (M := fun j : Fin 3 ↦ unitTask j) (fun j ↦ stochastic_unitTask j) hγ0 hγ1
    (fun _ ↦ by norm_num) (by norm_num) hopt k () hnn⟩
  · have hne : k + 1 ≠ k := by fin_cases k <;> decide
    rw [policyValue_unitTask]
    simp [hne]
  · rw [(mixValue_unitTask hγ0 hγ1 (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (fun j _ ↦ j) k).1,
      (mixValue_unitTask hγ0 hγ1 (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (fun j _ ↦ j) k).2]
    simp only [Finset.filter_eq', mem_univ, ite_true, sum_singleton]
    ring

/-! ### Two tasks with a compromise -/

-- The value of the game of the shares is `3/4`.
example (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (p : (Unit → Fin 3) → ℝ) (lam : Fin 2 → ℝ), (∀ σ, 0 ≤ p σ) ∧ ∑ σ, p σ = 1 ∧
      (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1 ∧
      (∀ k, 3 / 4 ≤ mixValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 p id () /
        optimalValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 ()) ∧
      ∀ σ, ∑ k, lam k * (policyValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 σ () /
        optimalValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 ()) ≤ 3 / 4 := by
  have h1 : 0 < 1 - γ := by linarith
  obtain ⟨hthird, -, hbest⟩ := twoTasks_best_share hγ0 hγ1
  have hthird' : ∀ k, policyValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 (fun _ ↦ 2) () =
      3 / 4 * optimalValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 () := fun k ↦ by
    have := hthird k
    simp only [mixValue, Fintype.sum_unique, one_mul] at this
    exact this
  have hval : ∀ k, policyValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 (fun _ ↦ 2) () =
      3 / 4 / (1 - γ) := fun k ↦ by
    have h := eq_policyValue_of_policyBellman_eq (stochastic_twoTasks k) hγ0 hγ1 (fun _ ↦ 2)
      (V := fun _ ↦ 3 / 4 / (1 - γ)) (by
        funext u
        fin_cases k <;> simp [policyBellman, qValue, twoTasks] <;> field_simp <;> ring)
    exact (congrFun h ()).symm
  have hpos : ∀ k, 0 < optimalValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 () := fun k ↦ by
    have := hthird' k
    rw [hval] at this
    have : 0 < 3 / 4 / (1 - γ) := by positivity
    linarith
  obtain ⟨p, lam, v, hp0, hp1, hl0, hl1, hcol, hrow, -, -⟩ := exists_saddle_share
    (M := twoTasks) stochastic_twoTasks hγ0 hγ1
    (fun k s a ↦ by fin_cases k <;> fin_cases a <;> norm_num [twoTasks]) () hpos
  have hv : v = 3 / 4 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨k, hk⟩ := hbest p hp0 hp1 id
      have := hcol k
      rw [le_div_iff₀ (hpos k)] at this
      nlinarith [hpos k]
    · have := hrow (fun _ ↦ 2)
      simp only [hthird', mul_div_assoc, div_self (hpos _).ne', mul_one] at this
      rw [← Finset.sum_mul, hl1, one_mul] at this
      exact this
  exact ⟨p, lam, hp0, hp1, hl0, hl1, hv ▸ hcol, hv ▸ hrow⟩

end CSLibExtTest.Algorithms.Lean.MDP.OnePolicyForManyRewards
