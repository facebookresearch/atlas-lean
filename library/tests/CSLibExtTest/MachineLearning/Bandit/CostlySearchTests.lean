/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.CostlySearch
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for costly search

Starting with value `0` in hand, consider two boxes, each with two equally likely outcomes:

* box `A` (label `0`) holds `3` surely and costs `1`, so its index is `2`;
* box `B` (label `1`) holds `0` or `4` and costs `1/2`, so its index is `3`.

* The index of `B` is the only solution of its equation.
* With `B` alone and nothing in hand, the best value is `3/2`.
* With both boxes, the index rule opens `B` first although `A` has the larger mean (`3` against
  `2`), and gets `5/2`; opening `A` first gets only `2`.
-/

open Finset MathlibExt.Probability.FiniteProbability

namespace Cslib.MachineLearning.Bandit.CostlySearch

-- The data: equal weights, the values, the costs and the indices.
private noncomputable def p₀ (_ : Fin 2) : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private def v₀ : Fin 2 → Fin 2 → ℝ := ![![3, 3], ![0, 4]]
private noncomputable def c₀ : Fin 2 → ℝ := ![1, 1 / 2]
private def σ₀ : Fin 2 → ℝ := ![2, 3]

private theorem hp₀ : ∀ i ω, 0 ≤ p₀ i ω := fun _ ω ↦ by fin_cases ω <;> norm_num [p₀]
private theorem hp1₀ : ∀ i, ∑ ω, p₀ i ω = 1 := fun _ ↦ by norm_num [p₀, Fin.sum_univ_two]
private theorem hσ₀ : ∀ i, expectation (p₀ i) (fun ω ↦ max (v₀ i ω - σ₀ i) 0) = c₀ i := by
  intro i
  fin_cases i <;> norm_num [expectation, p₀, v₀, σ₀, c₀, Fin.sum_univ_two]

-- The index of `B` is the only solution of `E (V_B - σ)⁺ = 1/2`.
example (τ : ℝ) (hτ : expectation (p₀ 1) (fun ω ↦ max (v₀ 1 ω - τ) 0) = 1 / 2) : τ = 3 :=
  ((existsUnique_index (hp₀ 1) (hp1₀ 1) (by norm_num : (0 : ℝ) < 1 / 2)).1.unique hτ
    ((hσ₀ 1).trans (by norm_num [c₀])))

-- The index rule for these boxes: `B` while it is closed and the value in hand is below `3`,
-- then `A` while it is closed and the value in hand is below `2`.
private noncomputable def rule (S : Finset (Fin 2)) (x : ℝ) : Option (Fin 2) :=
  if 1 ∈ S ∧ x < 3 then some 1 else if 0 ∈ S ∧ x < 2 then some 0 else none

private theorem rule_index : IsIndexPolicy σ₀ rule := by
  intro S x
  refine ⟨fun hle ↦ ?_, fun ⟨j, hj, hxj⟩ ↦ ?_⟩
  · have h1 : ¬ (1 ∈ S ∧ x < 3) := fun ⟨h, hx⟩ ↦ by have := hle 1 h; simp [σ₀] at this; linarith
    have h0 : ¬ (0 ∈ S ∧ x < 2) := fun ⟨h, hx⟩ ↦ by have := hle 0 h; simp [σ₀] at this; linarith
    simp [rule, h1, h0]
  · by_cases h1 : 1 ∈ S ∧ x < 3
    · refine ⟨1, h1.1, by simp [rule, h1], fun k _ ↦ ?_⟩
      fin_cases k <;> norm_num [σ₀]
    · have hj0 : j = 0 := by
        fin_cases j
        · rfl
        · exact absurd ⟨hj, by simpa [σ₀] using hxj⟩ h1
      subst hj0
      have hx : x < 2 := by simpa [σ₀] using hxj
      have h1S : 1 ∉ S := fun h ↦ h1 ⟨h, by linarith⟩
      refine ⟨0, hj, by simp [rule, h1, hj, hx], fun k hk ↦ ?_⟩
      fin_cases k
      · rfl
      · exact absurd hk h1S

-- The capped value of `A` alone is `max(y, 2)`.
private theorem capValue_A (y : ℝ) : capValue p₀ v₀ σ₀ {0} y = max y 2 := by
  rw [(policyValue_le_capValue hp₀ hp1₀ hσ₀).1 {0} 0 (mem_singleton_self 0) y]
  simp only [erase_singleton, capValue_empty]
  norm_num [expectation, p₀, v₀, σ₀, Fin.sum_univ_two]
  ring

-- The capped value of `B` alone, from `y`, is `(max(y, 0) + max(y, 3)) / 2`.
private theorem capValue_B (y : ℝ) :
    capValue p₀ v₀ σ₀ {1} y = (max y 0 + max y 3) / 2 := by
  rw [(policyValue_le_capValue hp₀ hp1₀ hσ₀).1 {1} 1 (mem_singleton_self 1) y]
  simp only [erase_singleton, capValue_empty]
  norm_num [expectation, p₀, v₀, σ₀, Fin.sum_univ_two]
  ring

-- With `B` alone and nothing in hand, the index rule gets the best value `3/2`.
example : policyValue p₀ v₀ c₀ rule {1} 0 = 3 / 2 := by
  rw [((policyValue_index hp₀ hp1₀ hσ₀).2 rule rule_index {1} 0).1, capValue_B]
  norm_num

-- With both boxes, the index rule opens `B` first and gets `5/2`, and no policy gets more.
example : policyValue p₀ v₀ c₀ rule univ 0 = 5 / 2 ∧
    ∀ π' : Finset (Fin 2) → ℝ → Option (Fin 2), policyValue p₀ v₀ c₀ π' univ 0 ≤ 5 / 2 := by
  have h5 : capValue p₀ v₀ σ₀ univ 0 = 5 / 2 := by
    rw [(policyValue_le_capValue hp₀ hp1₀ hσ₀).1 univ 1 (mem_univ 1) 0]
    have : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [this]
    simp only [capValue_A]
    norm_num [expectation, p₀, v₀, σ₀, Fin.sum_univ_two]
  obtain ⟨h1, h2⟩ := (policyValue_index hp₀ hp1₀ hσ₀).2 rule rule_index univ 0
  refine ⟨h1.trans h5, fun π' ↦ ?_⟩
  rw [← h5]
  exact (policyValue_le_capValue hp₀ hp1₀ hσ₀).2 π' univ 0

-- Opening `A` first, then following the rule, gets only `2`.
private noncomputable def openAFirst (S : Finset (Fin 2)) (x : ℝ) : Option (Fin 2) :=
  if 0 ∈ S then some 0 else rule S x

example : policyValue p₀ v₀ c₀ openAFirst univ 0 = 2 := by
  have hB : policyValue p₀ v₀ c₀ openAFirst {1} 3 = 3 := by
    have h : openAFirst {1} 3 = none := by simp [openAFirst, rule]
    exact policyValue_of_none p₀ v₀ c₀ h
  have hA : openAFirst univ 0 = some 0 := by simp [openAFirst]
  have : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [policyValue_of_some p₀ v₀ c₀ hA (mem_univ 0), this]
  have hv : ∀ ω, max (0 : ℝ) (v₀ 0 ω) = 3 := fun ω ↦ by fin_cases ω <;> norm_num [v₀]
  simp only [hv, hB]
  norm_num [expectation, p₀, Fin.sum_univ_two, c₀]

end Cslib.MachineLearning.Bandit.CostlySearch
