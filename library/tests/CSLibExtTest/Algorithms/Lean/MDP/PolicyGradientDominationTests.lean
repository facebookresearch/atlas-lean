/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.PolicyGradientDomination
import Mathlib.Tactic

/-!
# Tests for the characterization of optimal policies by first-order stationarity

* Leave or stay: one nonabsorbing state where leaving costs `1` and leads to an absorbing state
  without reward, while staying costs nothing. With `p` the probability of leaving, the value at
  the nonabsorbing state is `-p / (1 - γ + γ p)`, which is not concave in `p` for `γ > 0`;
  staying has no improving direction, and the theorem identifies it as optimal.
* Two absorbing states, the second rewarding its second action: from initial weights on the first
  state only, the policy that always plays the first action has no improving direction, and it is
  not optimal, so the positivity of the initial weights is needed.
-/

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy Finset

namespace CSLibExtTest.Algorithms.Lean.MDP.PolicyGradientDominationTests

variable {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

/-! ### Leave or stay -/

/-- State `0` is nonabsorbing: action `0` stays there for free, action `1` costs `1` and moves to
the absorbing state `1`, which pays nothing. -/
noncomputable def leaveOrStay : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if s = 0 ∧ a = 1 then -1 else 0
  prob s a s' := if s = 0 ∧ a = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0)

theorem leaveOrStay_stochastic : leaveOrStay.Stochastic :=
  ⟨fun _ _ _ ↦ by simp only [leaveOrStay]; split_ifs <;> norm_num,
    fun s a ↦ by fin_cases s <;> fin_cases a <;> simp [leaveOrStay]⟩

/-- The policy that leaves state `0` with probability `p`. -/
noncomputable def leaveWith (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    StochasticPolicy (Fin 2) (Fin 2) :=
  mix p hp0 hp1 (ofDet fun _ ↦ 0) (ofDet fun _ ↦ 1)

include hγ0 hγ1 in
theorem stochValue_leaveWith (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stochValue leaveOrStay γ leaveOrStay_stochastic hγ0 hγ1 (leaveWith p hp0 hp1) =
      fun s ↦ if s = 0 then -p / (1 - γ + γ * p) else 0 := by
  have hd : 0 < 1 - γ + γ * p := by nlinarith
  refine (eq_stochValue leaveOrStay_stochastic hγ0 hγ1 _ fun s ↦ ?_).symm
  fin_cases s
  · simp [leaveWith, mix_prob, ofDet_prob, qValue, leaveOrStay]
    field_simp
    ring
  · simp [leaveWith, mix_prob, ofDet_prob, qValue, leaveOrStay]

include hγ0 hγ1 in
-- The value is not concave along the mixtures of staying and leaving.
example (hγ : 0 < γ) :
    (stochValue leaveOrStay γ leaveOrStay_stochastic hγ0 hγ1 (leaveWith 0 le_rfl zero_le_one) 0 +
        stochValue leaveOrStay γ leaveOrStay_stochastic hγ0 hγ1
          (leaveWith 1 zero_le_one le_rfl) 0) / 2 >
      stochValue leaveOrStay γ leaveOrStay_stochastic hγ0 hγ1
        (leaveWith (1 / 2) (by norm_num) (by norm_num)) 0 := by
  simp only [stochValue_leaveWith hγ0 hγ1, ↓reduceIte]
  have hd : 0 < 1 - γ + γ * (1 / 2) := by linarith
  have h1 : -(1 / 2 : ℝ) / (1 - γ + γ * (1 / 2)) < -1 / 2 := by
    rw [div_lt_iff₀ hd]
    nlinarith
  have h2 : (1 : ℝ) - γ + γ * 1 = 1 := by ring
  rw [h2]
  norm_num at h1 ⊢
  linarith

include hγ0 hγ1 in
-- Staying has no improving direction, so it is optimal.
example : stochValue leaveOrStay γ leaveOrStay_stochastic hγ0 hγ1 (ofDet fun _ ↦ 0) =
    optimalValue leaveOrStay γ leaveOrStay_stochastic hγ0 hγ1 := by
  have hV : stochValue leaveOrStay γ leaveOrStay_stochastic hγ0 hγ1 (ofDet fun _ ↦ 0) = 0 := by
    have h := stochValue_leaveWith hγ0 hγ1 0 le_rfl zero_le_one
    have he : leaveWith 0 le_rfl zero_le_one = ofDet fun _ ↦ 0 :=
      funext fun s ↦ Convexity.StdSimplex.ext (by simp [leaveWith, mix])
    rw [he] at h
    rw [h]
    funext s
    simp
  obtain ⟨-, -, -, h3⟩ := policyObjective_sub_le_mul_iSup_advantage leaveOrStay_stochastic hγ0
    hγ1 (fun _ ↦ 1) (fun _ ↦ one_pos) (ofDet fun _ ↦ 0)
  funext s
  refine h3 (fun τ ↦ ?_) s
  refine sum_nonpos fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos ?_ ?_
  · exact mul_nonneg (inv_nonneg.2 (by linarith)) (sum_nonneg fun s₀ _ ↦
      mul_nonneg zero_le_one (occupancy_nonneg _ hγ0 hγ1 _ s₀ s))
  · refine sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (τ.prob_nonneg s a) ?_
    simp only [advantage, stochQValue, hV]
    simp only [qValue, leaveOrStay, Pi.zero_apply]
    split_ifs <;> norm_num

/-! ### Two absorbing states: positive initial weights are needed -/

/-- Two absorbing states; the second action at the second state pays `1`, everything else pays
`0`. -/
noncomputable def twoAbsorbing : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if s = 1 ∧ a = 1 then 1 else 0
  prob s _ s' := if s' = s then 1 else 0

theorem twoAbsorbing_stochastic : twoAbsorbing.Stochastic :=
  ⟨fun _ _ _ ↦ by simp only [twoAbsorbing]; split_ifs <;> norm_num,
    fun _ _ ↦ by simp [twoAbsorbing]⟩

include hγ0 hγ1 in
theorem stochValue_twoAbsorbing (b : Fin 2) :
    stochValue twoAbsorbing γ twoAbsorbing_stochastic hγ0 hγ1 (ofDet fun _ ↦ b) =
      fun s ↦ if s = 1 ∧ b = 1 then 1 / (1 - γ) else 0 := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  refine (eq_stochValue twoAbsorbing_stochastic hγ0 hγ1 _ fun s ↦ ?_).symm
  fin_cases s <;> fin_cases b <;> simp [ofDet_prob, qValue, twoAbsorbing]
  field_simp
  ring

include hγ0 hγ1 in
-- From initial weights on the first state only, always playing the first action has no improving
-- direction, and it is not optimal at the second state.
example :
    (∀ τ : StochasticPolicy (Fin 2) (Fin 2),
      ∑ s, ((1 - γ)⁻¹ * ∑ s₀, (Pi.single 0 1 : Fin 2 → ℝ) s₀ *
          occupancy twoAbsorbing_stochastic hγ0 hγ1 (ofDet fun _ ↦ 0) s₀ s) *
        ∑ a, τ.prob s a * advantage twoAbsorbing_stochastic hγ0 hγ1 (ofDet fun _ ↦ 0) s a ≤ 0) ∧
    stochValue twoAbsorbing γ twoAbsorbing_stochastic hγ0 hγ1 (ofDet fun _ ↦ 0) 1 <
      stochValue twoAbsorbing γ twoAbsorbing_stochastic hγ0 hγ1 (ofDet fun _ ↦ 1) 1 := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  refine ⟨fun τ ↦ ?_, ?_⟩
  · -- the chain that starts at the first state never visits the second one
    have hvis : mrpValue (policyKernel twoAbsorbing (ofDet fun _ ↦ 0))
        (policyKernel_mem twoAbsorbing_stochastic _) hγ0 hγ1 (Pi.single 1 1) =
        fun s ↦ if s = 1 then 1 / (1 - γ) else 0 := by
      refine (eq_mrpValue _ hγ0 hγ1 fun s ↦ ?_).symm
      fin_cases s <;> simp [policyKernel, ofDet_prob, twoAbsorbing]
      field_simp
      ring
    have hocc : occupancy twoAbsorbing_stochastic hγ0 hγ1 (ofDet fun _ ↦ 0) 0 1 = 0 := by
      simp [occupancy, visitation, hvis]
    have hV0 : stochValue twoAbsorbing γ twoAbsorbing_stochastic hγ0 hγ1 (ofDet fun _ ↦ 0) = 0 := by
      rw [stochValue_twoAbsorbing hγ0 hγ1]
      funext s
      simp
    simp only [Fin.sum_univ_two, Pi.single_apply, hocc, advantage, stochQValue, hV0]
    simp [qValue, twoAbsorbing]
  · simp only [stochValue_twoAbsorbing hγ0 hγ1]
    simp only [and_self, ↓reduceIte, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, and_false]
    exact one_div_pos.2 (by linarith)

end CSLibExtTest.Algorithms.Lean.MDP.PolicyGradientDominationTests
