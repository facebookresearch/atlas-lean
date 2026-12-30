/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.RewardErrorRadius

/-!
# How wrong the rewards may be: examples

* One state with two actions of rewards `1` and `0`: for every `0 ≤ γ < 1` the policy that takes
  the first action stays optimal exactly for errors of at most `1/2`.
* Two absorbing states with rewards `1 - γ` and `0` per step: the gap is `1`, the weight is
  `2 / (1 - γ)`, and the policy that stays stays optimal exactly for errors of at most
  `(1 - γ)/2`; for `γ = 9/10` the weight is `20`, the radius `1/20`, and an explicit reward at
  distance `1/19` makes the policy not optimal.
* For `γ = 0` every weight is `2`; for `ε = 0` the condition says that the policy is optimal.
* The normalized occupancy of the chain from a state `t` is `(1 - γ)` times the visits from `t`.
-/

namespace CSLibExtTest.RewardErrorRadius

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.RewardError

/-! ### One state with two actions -/

/-- One state, the action `true` with reward `1` and the action `false` with reward `0`. -/
@[nolint docBlame]
def oneState : MDP Unit Bool ℝ := ⟨fun _ a ↦ if a then 1 else 0, fun _ _ _ ↦ 1⟩

-- The single state is absorbing.
theorem oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [oneState]⟩

-- With one state the policy `true` stays optimal exactly for errors of at most `1/2`.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ r : Unit → Bool → ℝ, (∀ s a, |r s a - oneState.reward s a| ≤ ε) →
      policyValue ⟨r, oneState.prob⟩ γ oneState_stochastic hγ0 hγ1 (fun _ ↦ true) =
        optimalValue ⟨r, oneState.prob⟩ γ oneState_stochastic hγ0 hγ1) ↔ ε ≤ 1 / 2 := by
  rw [(optimal_for_close_rewards_attained oneState_stochastic hγ0 hγ1 (fun _ ↦ true) hε).1
    (fun _ _ _ ↦ rfl)]
  set V := policyValue oneState γ oneState_stochastic hγ0 hγ1 fun _ ↦ true
  have hV : V () = 1 + γ * V () := by
    have h := congrFun (policyBellman_policyValue oneState_stochastic hγ0 hγ1 fun _ ↦ true) ()
    simp only [policyBellman, qValue, oneState, ite_true, Finset.univ_unique,
      Finset.sum_singleton, one_mul] at h
    exact h.symm
  have hgap : V () - qValue oneState γ V () false = 1 := by
    simp only [qValue, oneState, Bool.false_eq_true, ite_false, Finset.univ_unique,
      Finset.sum_singleton, one_mul]
    linarith
  constructor
  · intro h
    have := h () false (by decide)
    rw [hgap] at this
    linarith
  · intro h s a ha
    have hs : s = () := rfl
    have ha' : a = false := by simpa using ha
    subst hs ha'
    rw [hgap]
    linarith

/-! ### Two absorbing states -/

/-- The state `true` stays with the action `true` and moves to the state `false` with the action
`false`; the state `false` is absorbing. The rewards are `1 - γ` for staying at `true`, `0` for
leaving it, and `0` and `-1` at `false`. -/
@[nolint docBlame]
noncomputable def twoStates (γ : ℝ) : MDP Bool Bool ℝ :=
  ⟨fun x b ↦ if x then (if b then 1 - γ else 0) else (if b then 0 else -1),
    fun x b u ↦ if x && b then (if u then 1 else 0) else (if u then 0 else 1)⟩

-- The transitions are probabilities.
theorem twoStates_stochastic (γ : ℝ) : (twoStates γ).Stochastic := by
  refine ⟨fun x b u ↦ ?_, fun x b ↦ ?_⟩
  · cases x <;> cases b <;> cases u <;> simp [twoStates]
  · cases x <;> cases b <;> simp [twoStates]

-- The values of the policy `true`: `1` at `true` and `0` at `false`.
theorem twoStates_value {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyValue (twoStates γ) γ (twoStates_stochastic γ) hγ0 hγ1 (fun _ ↦ true) =
      fun x ↦ if x then 1 else 0 := by
  refine (eq_policyValue_of_policyBellman_eq (twoStates_stochastic γ) hγ0 hγ1 _
    (funext fun x ↦ ?_)).symm
  cases x <;> simp [policyBellman, qValue, twoStates]

-- Both gaps of the action `false` are `1`.
theorem twoStates_gap {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x : Bool) :
    policyValue (twoStates γ) γ (twoStates_stochastic γ) hγ0 hγ1 (fun _ ↦ true) x -
      qValue (twoStates γ) γ
        (policyValue (twoStates γ) γ (twoStates_stochastic γ) hγ0 hγ1 (fun _ ↦ true)) x false =
      1 := by
  rw [twoStates_value hγ0 hγ1]
  cases x <;> simp [qValue, twoStates]

-- The weight of leaving `true` is `2 / (1 - γ)`, and the policy `true` stays optimal exactly for
-- errors of at most `(1 - γ)/2`.
theorem twoStates_radius {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    errorWeight (twoStates γ) γ (twoStates_stochastic γ) hγ0 hγ1 (fun _ ↦ true) true false =
      2 / (1 - γ) ∧
    ((∀ r : Bool → Bool → ℝ, (∀ s a, |r s a - (twoStates γ).reward s a| ≤ ε) →
      policyValue ⟨r, (twoStates γ).prob⟩ γ (twoStates_stochastic γ) hγ0 hγ1 (fun _ ↦ true) =
        optimalValue ⟨r, (twoStates γ).prob⟩ γ (twoStates_stochastic γ) hγ0 hγ1) ↔
      ε ≤ (1 - γ) / 2) := by
  have h := (optimal_for_close_rewards_attained (twoStates_stochastic γ) hγ0 hγ1 (fun _ ↦ true)
    hε).2 true false false (by decide) (fun u ↦ by cases u <;> simp [twoStates])
    (fun u ↦ by cases u <;> simp [twoStates]) (fun u ↦ by cases u <;> simp [twoStates])
  refine ⟨h.1, ?_⟩
  have hmin := h.2 fun x b hb ↦ by
    have : b = false := by simpa using hb
    subst this
    rw [twoStates_gap hγ0 hγ1, twoStates_gap hγ0 hγ1]
  rw [hmin, twoStates_gap hγ0 hγ1, mul_one]

-- For `γ = 9/10` the weight is `20` and the radius `1/20`.
example : errorWeight (twoStates (9 / 10)) (9 / 10) (twoStates_stochastic (9 / 10)) (by norm_num)
      (by norm_num) (fun _ ↦ true) true false = 20 ∧
    ∀ ε : ℝ, 0 ≤ ε → ((∀ r : Bool → Bool → ℝ,
      (∀ s a, |r s a - (twoStates (9 / 10)).reward s a| ≤ ε) →
      policyValue ⟨r, (twoStates (9 / 10)).prob⟩ (9 / 10) (twoStates_stochastic (9 / 10))
          (by norm_num) (by norm_num) (fun _ ↦ true) =
        optimalValue ⟨r, (twoStates (9 / 10)).prob⟩ (9 / 10) (twoStates_stochastic (9 / 10))
          (by norm_num) (by norm_num)) ↔ ε ≤ 1 / 20) := by
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · rw [(twoStates_radius (by norm_num) (by norm_num) le_rfl).1]
    norm_num
  · rw [(twoStates_radius (by norm_num) (by norm_num) hε).2]
    norm_num

/-- A reward at distance `1/19` from the rewards of `twoStates (9/10)`. -/
@[nolint docBlame]
noncomputable def farReward : Bool → Bool → ℝ :=
  fun x b ↦ if x then (if b then 1 / 10 - 1 / 19 else 1 / 19) else (if b then 1 / 19 else -1)

-- For `γ = 9/10`, the reward `farReward` is within `1/19` of the rewards and the policy `true`
-- is not optimal for it: leaving `true` is worth `10/19` against `9/19`.
example : (∀ s a, |farReward s a - (twoStates (9 / 10)).reward s a| ≤ 1 / 19) ∧
    policyValue ⟨farReward, (twoStates (9 / 10)).prob⟩ (9 / 10) (twoStates_stochastic (9 / 10))
        (by norm_num) (by norm_num) (fun _ ↦ true) ≠
      optimalValue ⟨farReward, (twoStates (9 / 10)).prob⟩ (9 / 10) (twoStates_stochastic (9 / 10))
        (by norm_num) (by norm_num) := by
  refine ⟨fun s a ↦ ?_, fun h ↦ ?_⟩
  · cases s <;> cases a <;> norm_num [farReward, twoStates, abs_le]
  set N : MDP Bool Bool ℝ := ⟨farReward, (twoStates (9 / 10)).prob⟩ with hN
  have hNs : N.Stochastic := twoStates_stochastic (9 / 10)
  have hW : policyValue N (9 / 10) hNs (by norm_num) (by norm_num) (fun _ ↦ true) =
      fun x ↦ if x then 9 / 19 else 10 / 19 := by
    refine (eq_policyValue_of_policyBellman_eq hNs (by norm_num) (by norm_num) _
      (funext fun x ↦ ?_)).symm
    cases x <;> norm_num [hN, policyBellman, qValue, twoStates, farReward]
  have hopt := bellman_optimalValue hNs (γ := 9 / 10) (by norm_num) (by norm_num)
  have h' : optimalValue N (9 / 10) hNs (by norm_num) (by norm_num) =
      fun x ↦ if x then 9 / 19 else 10 / 19 := by
    rw [← hW]
    exact h.symm
  have hle : qValue N (9 / 10) (optimalValue N (9 / 10) hNs (by norm_num) (by norm_num)) true
      false ≤ optimalValue N (9 / 10) hNs (by norm_num) (by norm_num) true := by
    conv_rhs => rw [← hopt]
    exact Finset.le_sup' _ (Finset.mem_univ false)
  rw [h'] at hle
  norm_num [hN, qValue, twoStates, farReward] at hle

/-! ### Degenerate cases -/

-- For `γ = 0` every weight is `2`.
example {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] {M : MDP S A ℝ}
    (hM : M.Stochastic) (π : S → A) (s : S) (a : A) :
    errorWeight M 0 hM le_rfl zero_lt_one π s a = 2 := by
  obtain ⟨-, h2, h3, -⟩ := errorWeight_bounds hM le_rfl zero_lt_one π s a
  norm_num at h3
  linarith

-- For `ε = 0` the condition says that the policy is optimal: no other action has a negative gap.
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] {M : MDP S A ℝ}
    (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) :
    policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 ↔
      ∀ s a, a ≠ π s → 0 ≤
        policyValue M γ hM hγ0 hγ1 π s - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a := by
  have h := optimal_for_close_rewards_iff hM hγ0 hγ1 π le_rfl
  simp only [zero_mul] at h
  rw [← h]
  constructor
  · intro hopt r hr
    have : r = M.reward := funext fun s ↦ funext fun a ↦ by
      have := hr s a
      rw [abs_nonpos_iff, sub_eq_zero] at this
      exact this
    subst this
    exact hopt
  · intro h'
    exact h' M.reward fun s a ↦ by simp

/-! ### The visits and the occupancy of the chain -/

-- From a state `t`, the normalized discounted occupancy of the chain of `π` is `(1 - γ)` times
-- the discounted visits.
example {S A : Type*} [Fintype S] [DecidableEq S] {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (t j : S) :
    chainOccupancy (fun s s' ↦ M.prob s (π s) s')
      ⟨fun s s' ↦ hM.1 s (π s) s', fun s ↦ hM.2 s (π s)⟩ γ hγ0 hγ1
      (fun s ↦ if s = t then 1 else 0) j = (1 - γ) * discountedVisits M γ hM hγ0 hγ1 π t j := by
  simp [chainOccupancy, discountedVisits]

end CSLibExtTest.RewardErrorRadius
