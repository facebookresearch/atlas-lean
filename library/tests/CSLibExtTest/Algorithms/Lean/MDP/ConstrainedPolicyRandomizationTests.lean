/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ConstrainedPolicyRandomization
import Mathlib.Tactic

/-!
# Tests for the randomization of optimal policies of constrained processes

* One state and two actions: the first earns `1` and costs `1`, the second earns and costs nothing,
  and the budget is half of the largest possible cost. Every feasible optimal policy plays each
  action with probability `1/2`, so randomization is needed, and the policy given by the theorem
  meets the constraint with equality and attains the bound, one randomization. With a budget larger
  than every cost, no constraint is met with equality and the policy given by the theorem is
  deterministic.
* Without constraints, the theorem gives an optimal deterministic policy: at every state it plays
  exactly one action with positive probability.
-/

open Cslib.Algorithms.Lean.MarkovDecision Finset

namespace CSLibExtTest.Algorithms.Lean.MDP.ConstrainedPolicyRandomizationTests

/-! ### One state, one constraint -/

/-- One state and two actions; action `0` earns `1`, action `1` earns nothing. -/
noncomputable def oneState : MDP Unit (Fin 2) ℝ where
  reward _ a := if a = 0 then 1 else 0
  prob _ _ _ := 1

theorem oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [oneState]⟩

theorem value_oneState {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (f : Unit → Fin 2 → ℝ)
    {π : Unit → Fin 2 → ℝ} (hπ : IsRowStochastic π) :
    stochPolicyValue { oneState with reward := f } γ oneState_stochastic hγ0 hγ1 π hπ () =
      (π () 0 * f () 0 + π () 1 * f () 1) / (1 - γ) := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  have hrow : π () 0 + π () 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.2 ()
  set V := stochPolicyValue { oneState with reward := f } γ oneState_stochastic hγ0 hγ1 π hπ
  have h := stochPolicyValue_eq (M := { oneState with reward := f }) oneState_stochastic hγ0 hγ1
    hπ ()
  simp only [Fin.sum_univ_two, qValue, Finset.univ_unique, Finset.sum_singleton] at h
  change V () = π () 0 * (f () 0 + γ * (1 * V ())) + π () 1 * (f () 1 + γ * (1 * V ())) at h
  rw [eq_div_iff h1]
  linear_combination h + γ * V () * hrow

theorem J_oneState {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (f : Unit → Fin 2 → ℝ)
    {π : Unit → Fin 2 → ℝ} (hπ : IsRowStochastic π) :
    ∑ s, (fun _ ↦ (1 : ℝ)) s *
        stochPolicyValue { oneState with reward := f } γ oneState_stochastic hγ0 hγ1 π hπ s =
      (π () 0 * f () 0 + π () 1 * f () 1) / (1 - γ) := by
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
  exact value_oneState hγ0 hγ1 f hπ

/-- The policy that plays both actions with probability `1/2`. -/
noncomputable def half : Unit → Fin 2 → ℝ := fun _ _ ↦ 1 / 2

theorem isRowStochastic_half : IsRowStochastic half :=
  ⟨fun _ _ ↦ by norm_num [half], fun _ ↦ by norm_num [half, Fin.sum_univ_two]⟩

-- With the budget `1/(2(1 - γ))`, every feasible optimal policy plays each action with
-- probability `1/2`.
theorem half_of_optimal {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π : Unit → Fin 2 → ℝ}
    (hπ : IsRowStochastic π)
    (hc : ∑ s, (fun _ ↦ (1 : ℝ)) s * stochPolicyValue { oneState with reward := oneState.reward }
      γ oneState_stochastic hγ0 hγ1 π hπ s ≤ 1 / (2 * (1 - γ)))
    (hopt : ∀ (π' : Unit → Fin 2 → ℝ) (hπ' : IsRowStochastic π'),
      ∑ s, (fun _ ↦ (1 : ℝ)) s * stochPolicyValue { oneState with reward := oneState.reward }
        γ oneState_stochastic hγ0 hγ1 π' hπ' s ≤ 1 / (2 * (1 - γ)) →
      ∑ s, (fun _ ↦ (1 : ℝ)) s * stochPolicyValue oneState γ oneState_stochastic hγ0 hγ1 π' hπ' s ≤
        ∑ s, (fun _ ↦ (1 : ℝ)) s * stochPolicyValue oneState γ oneState_stochastic hγ0 hγ1 π hπ s) :
    π () 0 = 1 / 2 ∧ π () 1 = 1 / 2 := by
  have hγ : 0 < 1 - γ := by linarith
  have hJ := J_oneState hγ0 hγ1
  have hhalfJ : (half () 0 * oneState.reward () 0 + half () 1 * oneState.reward () 1) / (1 - γ) =
      1 / (2 * (1 - γ)) := by
    simp only [half, oneState]
    field_simp
    norm_num
  have ho := hopt half isRowStochastic_half (by rw [hJ, hhalfJ])
  rw [hJ] at hc
  change _ ≤ ∑ s, (fun _ ↦ (1 : ℝ)) s *
    stochPolicyValue { oneState with reward := oneState.reward } γ oneState_stochastic hγ0 hγ1
      π hπ s at ho
  change ∑ s, (fun _ ↦ (1 : ℝ)) s *
    stochPolicyValue { oneState with reward := oneState.reward } γ oneState_stochastic hγ0 hγ1
      half isRowStochastic_half s ≤ _ at ho
  rw [hJ, hJ, hhalfJ] at ho
  have hrow : π () 0 + π () 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.2 ()
  simp only [oneState, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero] at hc ho
  have h0 : π () 0 = 1 / 2 := by
    rw [div_le_div_iff₀ hγ (by positivity)] at hc
    rw [div_le_div_iff₀ (by positivity) hγ] at ho
    nlinarith
  exact ⟨h0, by linarith⟩

-- The policy given by the theorem meets the constraint with equality, and its count is `1`.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (π : Unit → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      ∑ s, (fun _ ↦ (1 : ℝ)) s * stochPolicyValue { oneState with reward := oneState.reward } γ
        oneState_stochastic hγ0 hγ1 π hπ s = 1 / (2 * (1 - γ)) ∧
      ∑ s, ((univ.filter fun a ↦ 0 < π s a).card - 1) = 1 := by
  have hJ := J_oneState hγ0 hγ1
  have hhalfJ : (half () 0 * oneState.reward () 0 + half () 1 * oneState.reward () 1) / (1 - γ) =
      1 / (2 * (1 - γ)) := by
    simp only [half, oneState]
    field_simp
    norm_num
  obtain ⟨π, hπ, hc, hopt, -⟩ := exists_optimal_policy_sum_card_support_le (κ := Unit)
    oneState_stochastic hγ0 hγ1 (w := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ oneState.reward) (fun _ ↦ 1 / (2 * (1 - γ))) isRowStochastic_half
    (fun _ ↦ by rw [hJ, hhalfJ])
  obtain ⟨h0, h1⟩ := half_of_optimal hγ0 hγ1 hπ (hc ()) fun π' hπ' h ↦ hopt π' hπ' fun _ ↦ h
  refine ⟨π, hπ, ?_, ?_⟩
  · rw [hJ]
    simp only [oneState, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero, h0]
    field_simp
  have hall : (univ.filter fun a ↦ 0 < π () a) = univ :=
    filter_true_of_mem fun a _ ↦ by fin_cases a <;> simp [h0, h1]
  simp [hall]

-- With the budget `2/(1 - γ)`, larger than every cost, no constraint is met with equality, and
-- the policy given by the theorem is deterministic.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (π : Unit → Fin 2 → ℝ) (_ : IsRowStochastic π),
      (univ.filter fun a ↦ 0 < π () a).card = 1 := by
  have hγ : 0 < 1 - γ := by linarith
  have hJ := J_oneState hγ0 hγ1
  have hle : ∀ {π : Unit → Fin 2 → ℝ} (hπ : IsRowStochastic π),
      ∑ s, (fun _ ↦ (1 : ℝ)) s * stochPolicyValue { oneState with reward := oneState.reward } γ
        oneState_stochastic hγ0 hγ1 π hπ s < 2 / (1 - γ) := fun {π} hπ ↦ by
    have hrow : π () 0 + π () 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.2 ()
    rw [hJ, div_lt_div_iff_of_pos_right hγ]
    simp only [oneState, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero]
    linarith [hπ.1 () 1]
  obtain ⟨π, hπ, -, -, hc1, hc2⟩ := exists_optimal_policy_sum_card_support_le (κ := Unit)
    oneState_stochastic hγ0 hγ1 (w := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ oneState.reward) (fun _ ↦ 2 / (1 - γ)) isRowStochastic_half
    (fun _ ↦ (hle isRowStochastic_half).le)
  have hcount := hc1.trans hc2
  rw [filter_false_of_mem fun k _ ↦ (hle hπ).ne, card_empty, Nat.le_zero,
    Fintype.sum_unique] at hcount
  have h1 : (univ.filter fun a ↦ 0 < π () a).card - 1 = 0 := hcount
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hπ.2 ()]; exact one_ne_zero)
  have h2 : 1 ≤ (univ.filter fun a ↦ 0 < π () a).card :=
    card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ a, lt_of_le_of_ne (hπ.1 () a) (Ne.symm ha)⟩⟩
  exact ⟨π, hπ, by omega⟩

/-! ### No constraint -/

-- Without constraints, an optimal policy plays exactly one action at every state.
example {S A : Type*} [Fintype S] [Fintype A] {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {π₀ : S → A → ℝ}
    (hπ₀ : IsRowStochastic π₀) :
    ∃ (π : S → A → ℝ) (hπ : IsRowStochastic π),
      (∀ (π' : S → A → ℝ) (hπ' : IsRowStochastic π'),
        ∑ s, w s * stochPolicyValue M γ hM hγ0 hγ1 π' hπ' s ≤
          ∑ s, w s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s) ∧
      ∀ s, (univ.filter fun a ↦ 0 < π s a).card = 1 := by
  obtain ⟨π, hπ, -, hopt, hc1, hc2⟩ := exists_optimal_policy_sum_card_support_le (κ := Empty)
    hM hγ0 hγ1 hw (fun k ↦ k.elim) (fun k ↦ k.elim) hπ₀ fun k ↦ k.elim
  refine ⟨π, hπ, fun π' hπ' ↦ hopt π' hπ' fun k ↦ k.elim, fun s ↦ ?_⟩
  have h := (hc1.trans hc2).trans (card_le_univ _)
  rw [Fintype.card_eq_zero, Nat.le_zero, sum_eq_zero_iff] at h
  have h1 := h s (mem_univ s)
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hπ.2 s]; exact one_ne_zero)
  have h2 : 1 ≤ (univ.filter fun a ↦ 0 < π s a).card :=
    card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ a, lt_of_le_of_ne (hπ.1 s a) (Ne.symm ha)⟩⟩
  omega

end CSLibExtTest.Algorithms.Lean.MDP.ConstrainedPolicyRandomizationTests
