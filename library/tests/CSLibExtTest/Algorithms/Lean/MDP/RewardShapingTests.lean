/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.RewardShaping
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Tests for `CSLibExt.Algorithms.Lean.MDP.RewardShaping`. -/

namespace CSLibExtTest.Algorithms.Lean.MDP.RewardShaping

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.RewardShaping

-- A constant potential `φ` shapes the reward into `r - (1 - γ) φ`.
example {S A : Type*} [Fintype S] {M : MDP S A ℝ} (hM : M.Stochastic) (γ φ : ℝ) (s : S) (a : A) :
    (shaped M γ fun _ => φ).reward s a = M.reward s a - (1 - γ) * φ := by
  simp only [shaped]
  rw [← Finset.sum_mul, hM.2 s a]
  ring

-- The one-state, one-action process with reward `r`.
noncomputable def oneState (r : ℝ) : MDP Unit Unit ℝ where
  reward _ _ := r
  prob _ _ _ := 1

theorem oneState_stochastic (r : ℝ) : (oneState r).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

-- Its only policy has the value `r / (1 - γ)`.
theorem policyValue_oneState (r : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : Unit → Unit) :
    policyValue (oneState r) γ (oneState_stochastic r) hγ0 hγ1 π = fun _ => r / (1 - γ) := by
  refine (eq_policyValue_of_policyBellman_eq (oneState_stochastic r) hγ0 hγ1 π ?_).symm
  funext s
  have h : (1 : ℝ) - γ ≠ 0 := (sub_pos.2 hγ1).ne'
  simp only [policyBellman, qValue, oneState, Finset.univ_unique, Finset.sum_singleton, one_mul]
  field_simp
  ring

-- Shaping the one-state process subtracts the potential from its value.
example (r : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (Φ : Unit → ℝ) :
    policyValue (shaped (oneState r) γ Φ) γ (stochastic_shaped (oneState_stochastic r) γ Φ) hγ0
        hγ1 id () = r / (1 - γ) - Φ () := by
  rw [((shaped_spec (oneState_stochastic r) hγ0 hγ1 Φ).1 id), policyValue_oneState]
  rfl

-- The affine change `2 r + 1` gives `2 r / (1 - γ) + 1 / (1 - γ)`, which is the value of the
-- one-state process with reward `2 r + 1`.
example (r : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyValue (affine (oneState r) 2 1) γ (stochastic_affine (oneState_stochastic r) 2 1) hγ0
        hγ1 id () = (2 * r + 1) / (1 - γ) := by
  have h := congrFun ((affine_spec (oneState_stochastic r) hγ0 hγ1 two_pos 1).1 id) ()
  rw [h, policyValue_oneState]
  ring

-- The same value from the one-state formula, since the affine process is the one-state process
-- with reward `2 r + 1`.
example (r : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyValue (affine (oneState r) 2 1) γ (stochastic_affine (oneState_stochastic r) 2 1) hγ0
        hγ1 id () = (2 * r + 1) / (1 - γ) :=
  congrFun (policyValue_oneState (2 * r + 1) hγ0 hγ1 id) ()

-- A one-state process with two actions, rewards `1` for `true` and `0` for `false`.
noncomputable def twoActions : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

theorem twoActions_stochastic : twoActions.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [twoActions]⟩

-- Shaping keeps the optimal actions: `true` is optimal after shaping exactly when it is before.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (Φ : Unit → ℝ) :
    (∀ b, qValue (shaped twoActions γ Φ) γ (optimalValue (shaped twoActions γ Φ) γ
        (stochastic_shaped twoActions_stochastic γ Φ) hγ0 hγ1) () b ≤
      qValue (shaped twoActions γ Φ) γ (optimalValue (shaped twoActions γ Φ) γ
        (stochastic_shaped twoActions_stochastic γ Φ) hγ0 hγ1) () true) ↔
    ∀ b, qValue twoActions γ (optimalValue twoActions γ twoActions_stochastic hγ0 hγ1) () b ≤
      qValue twoActions γ (optimalValue twoActions γ twoActions_stochastic hγ0 hγ1) () true :=
  (shaped_spec twoActions_stochastic hγ0 hγ1 Φ).2.2.2.1 () true

-- In that process `true` is the optimal action, before and after any positive affine change.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∀ b, qValue (affine twoActions 3 (-5)) γ (optimalValue (affine twoActions 3 (-5)) γ
        (stochastic_affine twoActions_stochastic 3 (-5)) hγ0 hγ1) () b ≤
      qValue (affine twoActions 3 (-5)) γ (optimalValue (affine twoActions 3 (-5)) γ
        (stochastic_affine twoActions_stochastic 3 (-5)) hγ0 hγ1) () true := by
  rw [(affine_spec twoActions_stochastic hγ0 hγ1 (by norm_num : (0 : ℝ) < 3) (-5)).2.2.2.1]
  intro b
  cases b <;> simp [qValue, twoActions]

end CSLibExtTest.Algorithms.Lean.MDP.RewardShaping
