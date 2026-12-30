/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountOnOwnStates
import Mathlib.Tactic.NormNum

/-!
# Tests for discounting on the policy's own states

* One state: the value is the mean reward divided by `1 - γ`.
* Staying in each of two states: the means of the values under the two point masses are `1/(1 - γ)`
  and `2/(1 - γ)`.
* The example with two states at `γ = 1/4` and `γ = 3/4`, with numbers.
-/

open Finset
open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.DiscountOnOwnStates

namespace CSLibExtTest.Algorithms.Lean.MDP.DiscountOnOwnStates

/-! ### One state -/

-- With one state every policy has the stationary law `1`, and its value is its mean reward
-- divided by `1 - γ`.
example {A : Type} [Fintype A] (M : MDP Unit A ℝ) (hM : M.Stochastic) {π : Unit → A → ℝ}
    (hπ : IsRowStochastic π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    stochPolicyValue M γ hM hγ0 hγ1 π hπ () = policyReward M π () / (1 - γ) := by
  have hμ : ∀ s', ∑ s, (fun _ ↦ (1 : ℝ)) s * stateKernel M π s s' = (fun _ ↦ (1 : ℝ)) s' := by
    intro s'
    have := (isRowStochastic_stateKernel hM hπ).2 ()
    simpa [Fintype.sum_unique] using this
  have h := sum_mul_stochPolicyValue_of_stationary hM hγ0 hγ1 hπ hμ
  simpa [Fintype.sum_unique] using h

/-! ### Two states -/

-- Two states and two actions: the action `true` moves from the state `false` to the state `true`,
-- which is never left; the state `true` pays `2`, and the state `false` pays `1` for staying.
private def twoStates : MDP Bool Bool ℝ :=
  ⟨fun s a ↦ if s then 2 else if a then 0 else 1, fun s a s' ↦ if s' = (s || a) then 1 else 0⟩

private theorem twoStates_stochastic : twoStates.Stochastic := by
  refine ⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩
  · simp only [twoStates]
    split_ifs <;> norm_num
  · cases s <;> cases a <;> simp [twoStates]

-- Staying in each state: the means of the values under the two point masses are `1/(1 - γ)` and
-- `2/(1 - γ)`.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let V := stochPolicyValue twoStates γ twoStates_stochastic hγ0 hγ1
      (detPolicy fun _ ↦ false) (isRowStochastic_detPolicy _)
    (∑ s, (if s then 0 else 1) * V s = 1 / (1 - γ)) ∧
      ∑ s, (if s then 1 else 0) * V s = 2 / (1 - γ) := by
  intro V
  obtain ⟨-, -, hA0, -, hA1, -⟩ := fixed_start_ranking_depends_on_discount twoStates
    twoStates_stochastic (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hγ0 hγ1
  constructor
  · simp [hA0, V]
  · simp [hA1, V]

-- At `γ = 1/4`, from the state `false` staying is worth `4/3` and moving `2/3`; on their own
-- states the means are `4/3` and `8/3`.
example :
    let VA := stochPolicyValue twoStates (1 / 4) twoStates_stochastic (by norm_num) (by norm_num)
      (detPolicy fun _ ↦ false) (isRowStochastic_detPolicy _)
    let VB := stochPolicyValue twoStates (1 / 4) twoStates_stochastic (by norm_num) (by norm_num)
      (detPolicy fun _ ↦ true) (isRowStochastic_detPolicy _)
    VA false = 4 / 3 ∧ VB false = 2 / 3 ∧ VA true = 8 / 3 ∧ VB true = 8 / 3 := by
  intro VA VB
  obtain ⟨-, -, hA0, hB0, hA1, hB1, -⟩ := fixed_start_ranking_depends_on_discount twoStates
    twoStates_stochastic (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (γ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show VA false = _ from hA0]; norm_num
  · rw [show VB false = _ from hB0]; norm_num
  · rw [show VA true = _ from hA1]; norm_num
  · rw [show VB true = _ from hB1]; norm_num

-- At `γ = 3/4`, from the state `false` staying is worth `4` and moving `6`.
example :
    let VA := stochPolicyValue twoStates (3 / 4) twoStates_stochastic (by norm_num) (by norm_num)
      (detPolicy fun _ ↦ false) (isRowStochastic_detPolicy _)
    let VB := stochPolicyValue twoStates (3 / 4) twoStates_stochastic (by norm_num) (by norm_num)
      (detPolicy fun _ ↦ true) (isRowStochastic_detPolicy _)
    VA false = 4 ∧ VB false = 6 := by
  intro VA VB
  obtain ⟨-, -, hA0, hB0, -⟩ := fixed_start_ranking_depends_on_discount twoStates
    twoStates_stochastic (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (γ := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [show VA false = _ from hA0]; norm_num
  · rw [show VB false = _ from hB0]; norm_num

end CSLibExtTest.Algorithms.Lean.MDP.DiscountOnOwnStates
