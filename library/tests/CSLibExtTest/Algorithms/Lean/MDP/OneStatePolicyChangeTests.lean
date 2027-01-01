/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.OneStatePolicyChange
import Mathlib.Tactic

/-!
# Tests for policies that differ at one state

* One state and two actions with rewards `0` and `1`: the values of all policies form the segment
  between the constant functions `0` and `1 / (1 - γ)`, and the line reads
  `V^{π'} - V^π = (∑ a, π'(a) Q^π(a) - V^π) / (1 - γ)`.
* Two absorbing states and two actions, the reward `1` for playing at each state the action with
  its index: the policy that always plays the first action and the one that always plays the second
  differ at both states, and their values are not comparable, so the agreement at all but one state
  is needed for the line theorem.
-/

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy Convexity

namespace CSLibExtTest.Algorithms.Lean.MDP.OneStatePolicyChange

variable {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

/-! ### One state and two actions -/

/-- One state and two actions, with rewards `0` and `1`. -/
noncomputable def oneState : MDP Unit (Fin 2) ℝ where
  reward _ a := if a = 1 then 1 else 0
  prob _ _ _ := 1

theorem oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [oneState]⟩

include hγ0 hγ1 in
theorem stochValue_oneState (a : Fin 2) :
    stochValue oneState γ oneState_stochastic hγ0 hγ1 (ofDet fun _ ↦ a) =
      fun _ ↦ (if a = 1 then 1 else 0) / (1 - γ) := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  refine (eq_stochValue oneState_stochastic hγ0 hγ1 _ fun s ↦ ?_).symm
  simp only [ofDet_prob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, qValue, oneState, Finset.univ_unique, Finset.sum_singleton]
  field_simp
  ring

include hγ0 hγ1 in
-- With one state, every policy agrees with `π` at all other states, and the values fill the
-- segment between `0` and `1 / (1 - γ)`.
example (π : StochasticPolicy Unit (Fin 2)) :
    (fun π' ↦ stochValue oneState γ oneState_stochastic hγ0 hγ1 π') ''
        {π' : StochasticPolicy Unit (Fin 2) | ∀ s, s ≠ () → ∀ a, π'.prob s a = π.prob s a} =
      segment ℝ (fun _ ↦ 0) (fun _ ↦ 1 / (1 - γ)) := by
  obtain ⟨ℓ, u, -, h⟩ := image_stochValue_eq_segment oneState_stochastic hγ0 hγ1 π ()
  have hupd : ∀ a : Fin 2, Function.update π () (StdSimplex.single a) = ofDet fun _ ↦ a :=
    fun a ↦ funext fun s ↦ by simp [ofDet]
  rw [hupd, hupd, stochValue_oneState hγ0 hγ1, stochValue_oneState hγ0 hγ1] at h
  have hmem : ∀ a : Fin 2, (fun _ : Unit ↦ (if a = 1 then (1 : ℝ) else 0) / (1 - γ)) ∈
      segment ℝ (fun _ : Unit ↦ (if ℓ = 1 then (1 : ℝ) else 0) / (1 - γ))
        (fun _ ↦ (if u = 1 then 1 else 0) / (1 - γ)) := fun a ↦ by
    rw [← h]
    exact ⟨ofDet fun _ ↦ a, fun s hs ↦ absurd rfl hs, stochValue_oneState hγ0 hγ1 a⟩
  have hne : (fun _ : Unit ↦ (1 : ℝ) / (1 - γ)) ≠ fun _ ↦ 0 := fun e ↦ by
    have := congrFun e ()
    rw [div_eq_zero_iff] at this
    rcases this with h0 | h0 <;> linarith
  rw [h]
  fin_cases ℓ <;> fin_cases u
  · have := hmem 1
    simp only [segment_same, Set.mem_singleton_iff] at this
    exact absurd (by simpa using this) hne
  · simp
  · simp [segment_symm]
  · have := hmem 0
    simp only [segment_same, Set.mem_singleton_iff] at this
    exact absurd (by simpa using this.symm) hne

include hγ0 hγ1 in
-- With one state the visits are `1 / (1 - γ)` and the denominator of the line is `1`.
example (π π' : StochasticPolicy Unit (Fin 2)) :
    stochValue oneState γ oneState_stochastic hγ0 hγ1 π' () -
        stochValue oneState γ oneState_stochastic hγ0 hγ1 π () =
      (∑ a, π'.prob () a *
          qValue oneState γ (stochValue oneState γ oneState_stochastic hγ0 hγ1 π) () a -
        stochValue oneState γ oneState_stochastic hγ0 hγ1 π ()) / (1 - γ) := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  obtain ⟨-, h, -⟩ := stochValue_sub_eq_div_mul_visits oneState_stochastic hγ0 hγ1 π ()
  obtain ⟨-, h⟩ := h π' fun s hs ↦ absurd rfl hs
  have hone : (Pi.single () (1 : ℝ) : Unit → ℝ) = fun _ ↦ 1 := funext fun s ↦ by simp
  rw [h (), hone, mrpValue_const]
  simp only [oneState, Finset.univ_unique, Finset.sum_singleton, one_mul, ← Finset.sum_mul,
    π'.sum_prob]
  field_simp

/-! ### Two states: agreement at all but one state is needed -/

/-- Two absorbing states and two actions; playing at state `s` the action with index `s` earns
`1`, and every other choice earns `0`. -/
noncomputable def twoStates : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if a = s then 1 else 0
  prob s _ s' := if s' = s then 1 else 0

theorem twoStates_stochastic : twoStates.Stochastic :=
  ⟨fun _ _ _ ↦ by simp only [twoStates]; split_ifs <;> norm_num,
    fun _ _ ↦ by simp [twoStates]⟩

include hγ0 hγ1 in
theorem stochValue_twoStates (a : Fin 2) :
    stochValue twoStates γ twoStates_stochastic hγ0 hγ1 (ofDet fun _ ↦ a) =
      fun s ↦ (if a = s then 1 else 0) / (1 - γ) := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  refine (eq_stochValue twoStates_stochastic hγ0 hγ1 _ fun s ↦ ?_).symm
  simp only [ofDet_prob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, qValue, twoStates, Finset.sum_ite_eq']
  field_simp
  ring

include hγ0 hγ1 in
-- The two constant policies differ at both states, and their values are not comparable.
example : ¬ (stochValue twoStates γ twoStates_stochastic hγ0 hγ1 (ofDet fun _ ↦ 0) ≤
      stochValue twoStates γ twoStates_stochastic hγ0 hγ1 (ofDet fun _ ↦ 1) ∨
    stochValue twoStates γ twoStates_stochastic hγ0 hγ1 (ofDet fun _ ↦ 1) ≤
      stochValue twoStates γ twoStates_stochastic hγ0 hγ1 (ofDet fun _ ↦ 0)) := by
  have hpos : 0 < 1 / (1 - γ) := by
    apply div_pos one_pos
    linarith
  rw [stochValue_twoStates hγ0 hγ1, stochValue_twoStates hγ0 hγ1]
  rintro (h | h)
  · have := h 0
    simp at this
    linarith
  · have := h 1
    simp at this
    linarith

end CSLibExtTest.Algorithms.Lean.MDP.OneStatePolicyChange
