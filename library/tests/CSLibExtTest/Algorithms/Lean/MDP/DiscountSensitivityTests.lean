/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.DiscountSensitivity

/-!
# Tests for the sensitivity of values to the discount factor

* A one-state, one-action MDP with reward `r`: its value with discount `γ` is `r / (1 - γ)`, so
  the two values differ by exactly `|r| |γ - γ'| / ((1 - γ)(1 - γ'))` and the bound is attained.
* Equal discount factors give the bound `0`, for policy values and for optimal values.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.DiscountSensitivity

open Cslib.Algorithms.Lean.MarkovDecision

/-! ### One state -/

/-- One state, one action, reward `r` and a self-loop. -/
def oneState (r : ℝ) : MDP Unit Unit ℝ where
  reward _ _ := r
  prob _ _ _ := 1

theorem oneState_stochastic (r : ℝ) : (oneState r).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

theorem policyValue_oneState (r : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyValue (oneState r) γ (oneState_stochastic r) hγ0 hγ1 (fun _ => ()) =
      fun _ => r / (1 - γ) := by
  refine (eq_policyValue_of_policyBellman_eq (oneState_stochastic r) hγ0 hγ1 _ ?_).symm
  funext s
  have h1 : (1 - γ) ≠ 0 := by linarith
  simp only [policyBellman, qValue, oneState, Fintype.univ_punit, Finset.sum_singleton, one_mul]
  field_simp
  ring

-- The values `r / (1 - γ)` and `r / (1 - γ')` attain the bound.
example (r : ℝ) {γ γ' : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hγ0' : 0 ≤ γ') (hγ1' : γ' < 1) :
    |policyValue (oneState r) γ (oneState_stochastic r) hγ0 hγ1 (fun _ => ()) () -
        policyValue (oneState r) γ' (oneState_stochastic r) hγ0' hγ1' (fun _ => ()) ()| =
      |r| * |γ - γ'| / ((1 - γ) * (1 - γ')) := by
  have h1 : 0 < 1 - γ := by linarith
  have h2 : 0 < 1 - γ' := by linarith
  rw [policyValue_oneState, policyValue_oneState,
    show r / (1 - γ) - r / (1 - γ') = r * (γ - γ') / ((1 - γ) * (1 - γ')) by field_simp; ring,
    abs_div, abs_mul, abs_of_pos (mul_pos h1 h2)]

-- The theorem gives the same bound with `R = |r|`.
example (r : ℝ) {γ γ' : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hγ0' : 0 ≤ γ') (hγ1' : γ' < 1) :
    |policyValue (oneState r) γ (oneState_stochastic r) hγ0 hγ1 (fun _ => ()) () -
        policyValue (oneState r) γ' (oneState_stochastic r) hγ0' hγ1' (fun _ => ()) ()| ≤
      |r| * |γ - γ'| / ((1 - γ) * (1 - γ')) :=
  abs_policyValue_sub_le (oneState_stochastic r) (fun _ _ => le_rfl) hγ0 hγ1 hγ0' hγ1' _ ()

/-! ### Equal discount factors -/

example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic)
    {R : ℝ} (hR : ∀ s a, |M.reward s a| ≤ R) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    R * |γ - γ| / ((1 - γ) * (1 - γ)) = 0 ∧
      |optimalValue M γ hM hγ0 hγ1 s - optimalValue M γ hM hγ0 hγ1 s| ≤
        R * |γ - γ| / ((1 - γ) * (1 - γ)) :=
  ⟨by simp, abs_optimalValue_sub_le hM hR hγ0 hγ1 hγ0 hγ1 s⟩

example {S A : Type*} [Fintype S] [Fintype A] {M : MDP S A ℝ} (hM : M.Stochastic) {R : ℝ}
    (hR : ∀ s a, |M.reward s a| ≤ R) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π : S → A → ℝ}
    (hπ : IsRowStochastic π) (s : S) :
    R * |γ - γ| / ((1 - γ) * (1 - γ)) = 0 ∧
      |stochPolicyValue M γ hM hγ0 hγ1 π hπ s - stochPolicyValue M γ hM hγ0 hγ1 π hπ s| ≤
        R * |γ - γ| / ((1 - γ) * (1 - γ)) :=
  ⟨by simp, abs_stochPolicyValue_sub_le hM hR hγ0 hγ1 hγ0 hγ1 hπ s⟩

end CSLibExtTest.Algorithms.Lean.MDP.DiscountSensitivity
