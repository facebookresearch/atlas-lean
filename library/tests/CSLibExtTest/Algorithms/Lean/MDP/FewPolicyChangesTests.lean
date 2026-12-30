/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.FewPolicyChanges
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for few policy changes

* One state, with the rewards `0` and `1` and `γ = 1/2`: with the threshold `1/2` one action
  changes, and the number of changes times the threshold, `1/2`, is below the gap `2` of the first
  policy to the optimal value.
* No discount, `γ = 0`: with the threshold `1` and a gain of `1` nothing changes, and the loss is
  `1`, the threshold itself.
* An optimal policy: no step with a threshold `ε ≥ 0` starts from it.
* Two states with numbers: with `γ = 1/2` and the threshold `1/2`, only the state of gain `1`
  changes; after the change no gain exceeds `1/2`, and the loss is `1/2`, at most `1`.

Every hypothesis of the statements is proved.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.FewPolicyChanges

namespace CSLibExtTest.Algorithms.Lean.MDP.FewPolicyChanges

/-! ### One state and no discount -/

/-- **One state.** With the rewards `0` and `1`, `γ = 1/2` and the threshold `1/2`, switching from
the action `0` to the action `1` is a step with the threshold, and the number of changes times the
threshold is below the total gap between the optimal value and the first value. -/
theorem one_state :
    IsThresholdStep (smallGain 1) (1 / 2) (smallGain_stochastic 1) (by norm_num) (by norm_num)
        (1 / 2) (fun _ => 0) (fun _ => 1) ∧
      (∑ n ∈ range 1, (changedStates ((fun n : ℕ => if n = 0 then (fun _ : Fin 1 => (0 : Fin 2))
        else fun _ => 1) n) ((fun n : ℕ => if n = 0 then (fun _ : Fin 1 => (0 : Fin 2))
        else fun _ => 1) (n + 1))).card : ℝ) * (1 / 2) <
        ∑ s, (optimalValue (smallGain 1) (1 / 2) (smallGain_stochastic 1) (by norm_num)
          (by norm_num) s - policyValue (smallGain 1) (1 / 2) (smallGain_stochastic 1)
          (by norm_num) (by norm_num) (fun _ => 0) s) := by
  have hstep := (small_gains (γ := 1 / 2) one_pos (by norm_num) (by norm_num)).2.1 (1 / 2)
    (by norm_num)
  refine ⟨hstep, ?_⟩
  have h := (few_changes (γ := 1 / 2) (smallGain_stochastic 1) (by norm_num) (by norm_num)
    (ε := 1 / 2) (by norm_num)
    (fun n => if n = 0 then (fun _ => 0) else fun _ => 1) 1 (fun n hn => by
      have : n = 0 := by omega
      subst this
      simpa using hstep)).2.2.1 one_pos
  simpa using h

/-- **No discount.** With `γ = 0`, the rewards `0` and `1` and the threshold `1`, no step with the
threshold starts from the action `0`, and its loss is `1`. -/
theorem no_discount :
    (∀ π' : Fin 1 → Fin 2, ¬ IsThresholdStep (smallGain 1) 0 (smallGain_stochastic 1) le_rfl
      zero_lt_one 1 (fun _ => 0) π') ∧
      optimalValue (smallGain 1) 0 (smallGain_stochastic 1) le_rfl zero_lt_one 0 -
        policyValue (smallGain 1) 0 (smallGain_stochastic 1) le_rfl zero_lt_one (fun _ => 0) 0 =
        1 := by
  obtain ⟨-, -, h⟩ := small_gains (γ := 0) one_pos le_rfl zero_lt_one
  obtain ⟨h1, h2, -⟩ := h 1 le_rfl
  exact ⟨h1, by rw [h2]; norm_num⟩

/-! ### An optimal policy -/

/-- **An optimal policy.** From a policy that is greedy for the optimal value, no step with a
threshold `ε ≥ 0` exists. -/
theorem optimal_policy {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ε : ℝ}
    (hε : 0 ≤ ε) (π' : S → A) :
    ¬ IsThresholdStep M γ hM hγ0 hγ1 ε (greedy M γ (optimalValue M γ hM hγ0 hγ1)) π' := by
  rintro ⟨⟨s, hs⟩, h⟩
  have h1 := h s hs
  rw [policyValue_greedy hM hγ0 hγ1] at h1
  have h2 : qValue M γ (optimalValue M γ hM hγ0 hγ1) s (π' s) ≤
      optimalValue M γ hM hγ0 hγ1 s := by
    rw [← congrFun (bellman_optimalValue hM hγ0 hγ1) s]
    exact le_sup' (qValue M γ (optimalValue M γ hM hγ0 hγ1) s) (mem_univ (π' s))
  linarith

/-! ### Two states -/

/-- Two states that never change; at the state `0` the actions pay `0` and `1/4`, at the state `1`
they pay `1` and `0`. -/
noncomputable def twoStates : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := ![![0, 1 / 4], ![1, 0]] s a
  prob s _ s' := if s' = s then 1 else 0

/-- The two states form a stochastic process. -/
theorem twoStates_stochastic : twoStates.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [twoStates]
    split_ifs <;> norm_num
  · simp [twoStates]

-- The value of a policy of the two states with `γ = 1/2`.
private lemma twoStates_value (π : Fin 2 → Fin 2) :
    policyValue twoStates (1 / 2) twoStates_stochastic (by norm_num) (by norm_num) π =
      fun s => 2 * twoStates.reward s (π s) := by
  refine (eq_policyValue_of_policyBellman_eq _ _ _ _ (funext fun s => ?_)).symm
  simp only [policyBellman, qValue, twoStates]
  simp
  ring

/-- **Two states.** With `γ = 1/2` and the threshold `1/2`, from the policy that takes the
action `0` at the state `0` and `1` at the state `1`, changing only the state `1` to the action `0`
is a step with the threshold; after it no gain exceeds `1/2`, and the loss is `1/2` at the
state `0`, at most `1`. -/
theorem two_states :
    IsThresholdStep twoStates (1 / 2) twoStates_stochastic (by norm_num) (by norm_num) (1 / 2)
        ![0, 1] ![0, 0] ∧
      (∀ s a, qValue twoStates (1 / 2) (policyValue twoStates (1 / 2) twoStates_stochastic
        (by norm_num) (by norm_num) ![0, 0]) s a ≤ policyValue twoStates (1 / 2)
          twoStates_stochastic (by norm_num) (by norm_num) ![0, 0] s + 1 / 2) ∧
      optimalValue twoStates (1 / 2) twoStates_stochastic (by norm_num) (by norm_num) 0 -
        policyValue twoStates (1 / 2) twoStates_stochastic (by norm_num) (by norm_num)
          ![0, 0] 0 ≤ 1 := by
  have hstop : ∀ s a, qValue twoStates (1 / 2) (policyValue twoStates (1 / 2)
      twoStates_stochastic (by norm_num) (by norm_num) ![0, 0]) s a ≤ policyValue twoStates
        (1 / 2) twoStates_stochastic (by norm_num) (by norm_num) ![0, 0] s + 1 / 2 := by
    intro s a
    rw [twoStates_value]
    fin_cases s <;> fin_cases a <;> simp [qValue, twoStates] <;> norm_num
  refine ⟨⟨⟨1, by simp [changedStates]⟩, fun s hs => ?_⟩, hstop, ?_⟩
  · have : s = 1 := by
      fin_cases s
      · simp [changedStates] at hs
      · rfl
    subst this
    rw [twoStates_value]
    simp [qValue, twoStates]
    norm_num
  · have := (little_loss twoStates_stochastic (by norm_num) (by norm_num) hstop 0).2
    norm_num at this
    linarith

end CSLibExtTest.Algorithms.Lean.MDP.FewPolicyChanges
