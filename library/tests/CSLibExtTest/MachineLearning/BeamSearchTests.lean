/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BeamSearch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the width of beam search

Two tokens `true` and `false`, sequences of length `2`, and the scores `f(true false) = 1`,
`f(false false) = 3/4` and `0` for the two other sequences. The values are `V(∅) = 1`,
`V(true) = 1` and `V(false) = 3/4`.

* Exact estimates and width `1`: the greedy run `∅, true, true false` ends with the best sequence.
* `ε = 1/4`: two prefixes of each length are within `2ε = 1/2` of the best, so width `2` keeps the
  best sequence, while width `1` can lose it.
-/

open Finset

namespace Cslib.MachineLearning.BeamSearch

-- The scores.
private noncomputable def f₀ (l : List Bool) : ℝ :=
  if l = [true, false] then 1 else if l = [false, false] then 3 / 4 else 0

private theorem V_true : prefixValue f₀ 2 [true] = 1 := by
  simp [prefixValue, value, f₀]

private theorem V_false : prefixValue f₀ 2 [false] = 3 / 4 := by
  simp [prefixValue, value, f₀]
  norm_num

private theorem V_nil : prefixValue f₀ 2 [] = 1 := by
  simp [prefixValue, value, f₀]
  norm_num

private theorem V_two {p : List Bool} (hp : p.length = 2) : prefixValue f₀ 2 p = f₀ p := by
  simp [prefixValue, hp, value]

private theorem prefixes_one : (prefixes 1 : Finset (List Bool)) = {[true], [false]} := by
  decide

private theorem prefixes_two : (prefixes 2 : Finset (List Bool)) =
    {[true, true], [true, false], [false, true], [false, false]} := by
  decide

private theorem children_nil : children ({[]} : Finset (List Bool)) = {[true], [false]} := by
  decide

private theorem children_true : children ({[true]} : Finset (List Bool)) =
    {[true, true], [true, false]} := by
  decide

private theorem children_one : children ({[true], [false]} : Finset (List Bool)) =
    {[true, true], [true, false], [false, true], [false, false]} := by
  decide

/-! ### The value of a prefix -/

-- Every completion of `false` scores at most `3/4`.
example : ∀ q : List Bool, ([false] ++ q).length = 2 → f₀ ([false] ++ q) ≤ 3 / 4 := by
  intro q hq
  have := ((prefixValue_spec f₀ 2).1 [false] (by simp)).1 q hq
  rwa [V_false] at this

/-! ### Exact estimates and width `1` -/

-- The greedy run `∅, true, true false`.
private def B₁ : ℕ → Finset (List Bool) := fun n ↦
  if n = 0 then {[]} else if n = 1 then {[true]} else {[true, false]}

private theorem step₁₀ : IsBeamStep 1 (prefixValue f₀ 2) {[]} {[true]} := by
  refine ⟨by rw [children_nil]; decide, by rw [children_nil]; decide, ?_⟩
  intro c hc hcS b hb
  rw [children_nil] at hc
  simp only [mem_insert, mem_singleton] at hc hcS hb
  rcases hb with rfl
  rcases hc with rfl | rfl
  · exact absurd rfl hcS
  · rw [V_true, V_false]; norm_num

private theorem step₁₁ : IsBeamStep 1 (prefixValue f₀ 2) {[true]} {[true, false]} := by
  refine ⟨by rw [children_true]; decide, by rw [children_true]; decide, ?_⟩
  intro c hc hcS b hb
  rw [children_true] at hc
  simp only [mem_insert, mem_singleton] at hc hcS hb
  rcases hb with rfl
  rcases hc with rfl | rfl
  · rw [V_two rfl, V_two rfl]; norm_num [f₀]
  · exact absurd rfl hcS

private theorem run₁ : IsBeamRun 1 (prefixValue f₀ 2) 2 B₁ := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  interval_cases t
  exacts [step₁₀, step₁₁]

-- With `ε = 0` exactly one prefix of each length is optimal.
private theorem count₀ : ∀ t, 1 ≤ t → t ≤ 2 → nearOptimalCount f₀ 2 0 t ≤ 1 := by
  intro t ht1 ht2
  interval_cases t
  · refine (card_le_card (t := {[true]}) fun p hp ↦ ?_).trans (card_singleton _).le
    rw [mem_filter, prefixes_one] at hp
    simp only [mem_insert, mem_singleton] at hp ⊢
    rcases hp with ⟨rfl | rfl, h⟩
    · rfl
    · rw [V_nil, V_false] at h; norm_num at h
  · refine (card_le_card (t := {[true, false]}) fun p hp ↦ ?_).trans (card_singleton _).le
    rw [mem_filter, prefixes_two] at hp
    simp only [mem_insert, mem_singleton] at hp ⊢
    rcases hp with ⟨rfl | rfl | rfl | rfl, h⟩ <;> rw [V_nil, V_two rfl] at h <;>
      norm_num [f₀] at h

-- Width `1` already ends within `2εH = 0` of the best score.
example : ∃ p ∈ B₁ 2, p.length = 2 ∧ prefixValue f₀ 2 [] - 2 * 0 * 2 ≤ f₀ p := by
  have := (exists_mem_beam_ge (f := f₀) le_rfl run₁ (ε := 0) fun p _ _ ↦ by simp).2
  exact_mod_cast this

-- With exact estimates the greedy run ends with a best sequence.
example : ∃ p ∈ B₁ 2, p.length = 2 ∧ ∀ s : List Bool, s.length = 2 → f₀ s ≤ f₀ p :=
  (exists_mem_beam_eq run₁ (ε := 0) (fun p _ _ ↦ by simp) count₀).2

/-! ### `ε = 1/4` -/

-- The run of width `2` with exact estimates.
private def B₂ : ℕ → Finset (List Bool) := fun n ↦
  if n = 0 then {[]} else if n = 1 then {[true], [false]} else {[true, false], [false, false]}

private theorem step₂₀ : IsBeamStep 2 (prefixValue f₀ 2) {[]} {[true], [false]} := by
  refine ⟨by rw [children_nil], by rw [children_nil]; decide, ?_⟩
  intro c hc hcS
  rw [children_nil] at hc
  exact absurd hc hcS

private theorem step₂₁ :
    IsBeamStep 2 (prefixValue f₀ 2) {[true], [false]} {[true, false], [false, false]} := by
  refine ⟨by rw [children_one]; decide, by rw [children_one]; decide, ?_⟩
  intro c hc hcS b hb
  rw [children_one] at hc
  simp only [mem_insert, mem_singleton] at hc hcS hb
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;>
    first | (exfalso; apply hcS; simp; done) | (rw [V_two rfl, V_two rfl]; norm_num [f₀])

private theorem run₂ : IsBeamRun 2 (prefixValue f₀ 2) 2 B₂ := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  interval_cases t
  exacts [step₂₀, step₂₁]

-- With `ε = 1/4` at most two prefixes of each length are within `1/2` of the best.
private theorem count₁ : ∀ t, 1 ≤ t → t ≤ 2 → nearOptimalCount f₀ 2 (1 / 4) t ≤ 2 := by
  intro t ht1 ht2
  interval_cases t
  · exact (card_filter_le _ _).trans (by rw [prefixes_one]; decide)
  · refine (card_le_card (t := {[true, false], [false, false]}) fun p hp ↦ ?_).trans
      (by decide)
    rw [mem_filter, prefixes_two] at hp
    simp only [mem_insert, mem_singleton] at hp ⊢
    rcases hp with ⟨rfl | rfl | rfl | rfl, h⟩ <;> rw [V_nil, V_two rfl] at h <;>
      norm_num [f₀] at h <;> simp

-- Width `2` keeps the best sequence, with estimates within `1/4`.
example : ∃ p ∈ B₂ 2, p.length = 2 ∧ ∀ s : List Bool, s.length = 2 → f₀ s ≤ f₀ p :=
  (exists_mem_beam_eq run₂ (ε := 1 / 4) (fun p _ _ ↦ by simp) count₁).2

-- Width `1` can lose every best sequence: two prefixes of length `1` are within `1/2`.
example : ∃ Vh : List Bool → ℝ,
    (∀ p : List Bool, p ≠ [] → p.length ≤ 2 → |Vh p - prefixValue f₀ 2 p| ≤ 1 / 4) ∧
    ∃ B : ℕ → Finset (List Bool), IsBeamRun 1 Vh 2 B ∧
      (∀ q ∈ B 1, prefixValue f₀ 2 q < prefixValue f₀ 2 []) ∧
      ∀ q ∈ B 2, f₀ q < prefixValue f₀ 2 [] := by
  refine (exists_beam_lt f₀ (H := 2) (k := 1) (t := 1) (by norm_num) le_rfl
    (by norm_num)).2 ?_ ?_
  · intro s s' _ _ hs hs'
    rw [V_nil] at hs hs'
    have e : ∀ l : List Bool, f₀ l = 1 → l = [true, false] := fun l hl ↦ by
      unfold f₀ at hl
      split_ifs at hl with h1 h2 <;> first | exact h1 | norm_num at hl
    rw [e s hs, e s' hs']
  · have : ({[true], [false]} : Finset (List Bool)) ⊆
        (prefixes 1).filter fun p ↦ prefixValue f₀ 2 [] - 2 * (1 / 4) ≤ prefixValue f₀ 2 p := by
      intro p hp
      rw [mem_filter, prefixes_one]
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · refine ⟨by decide, ?_⟩; rw [V_nil, V_true]; norm_num
      · refine ⟨by decide, ?_⟩; rw [V_nil, V_false]; norm_num
    have h := card_le_card this
    simp only [nearOptimalCount]
    exact lt_of_lt_of_le (by decide) h

end Cslib.MachineLearning.BeamSearch
