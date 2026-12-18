/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeightedPolymatroidGame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A proper bottleneck with unequal weights, and a zero-rank boundary case -/

open Convexity Finset MathlibExt.GameTheory.WeightedPolymatroidGame

namespace MathlibExtTest.WeightedPolymatroidGame

-- The first two coordinates share capacity 3; the third has separate capacity 4.
private def cap (S : Finset (Fin 3)) : ℕ :=
  (if 0 ∈ S ∨ 1 ∈ S then 3 else 0) + (if 2 ∈ S then 4 else 0)

private def rank (S : Finset (Fin 3)) : ℝ := cap S
private def cost (i : Fin 3) : ℕ := if i = 0 then 2 else 1
private noncomputable def weight (i : Fin 3) : ℝ := (cost i : ℝ)⁻¹
private def pair : Finset (Fin 3) := {0, 1}
private theorem pair_ne : pair.Nonempty := by decide
private theorem positive (i) : 0 < weight i := by fin_cases i <;> norm_num [weight, cost]

-- These are probabilities on the coordinates, not the weighted pure-direction vectors.
example : let q := inverseWeightLottery weight positive pair pair_ne
    q.weights 0 = 2 / 3 ∧ q.weights 1 = 1 / 3 ∧ q.weights 2 = 0 := by
  norm_num [inverseWeightLottery, weight, cost, pair, Finset.sum_insert]

private theorem mass (S : Finset (Fin 3)) : (∑ i ∈ S, (weight i)⁻¹) = (∑ i ∈ S, cost i : ℕ) := by
  simp [weight]

private theorem least_ratio : IsLeast {r | ∃ T : Finset (Fin 3), T.Nonempty ∧
    rank T / (∑ i ∈ T, (weight i)⁻¹) = r} 1 := by
  constructor
  · exact ⟨pair, pair_ne, by norm_num [rank, cap, pair, weight, cost]⟩
  · rintro _ ⟨T, ht, rfl⟩
    apply (le_div_iff₀ (sum_pos (fun i _ => inv_pos.mpr (positive i)) ht)).2
    rw [one_mul, mass]
    have h : ∀ A : Finset (Fin 3), ∑ i ∈ A, cost i ≤ cap A := by decide
    unfold rank
    exact_mod_cast h T

-- The bottleneck is not the whole ground set; the vector of coordinate lower bounds
-- has mass 4, below the base total 7. The actual maximin is nevertheless 1.
example : (⨆ x : {x // IsBase rank x}, ⨅ q : StdSimplex ℝ (Fin 3), payoff weight x.val q) = 1 := by
  have hn : Monotone rank := by
    have h : ∀ A B : Finset (Fin 3), A ⊆ B → cap A ≤ cap B := by decide
    intro A B hab
    unfold rank
    exact_mod_cast h A B hab
  have hs (A B) : rank (A ∪ B) + rank (A ∩ B) ≤ rank A + rank B := by
    have h : ∀ C D : Finset (Fin 3), cap (C ∪ D) + cap (C ∩ D) ≤ cap C + cap D := by decide
    unfold rank
    exact_mod_cast h A B
  exact (value_and_saddle rank (by norm_num [rank, cap]) hn hs weight positive).1.unique least_ratio

-- With identically zero rank, every nonempty subset minimizes, including both singletons.
example (S : Finset (Fin 2)) (hs : S.Nonempty) :
    ∃ x, IsBase (fun _ => 0) x ∧
      (∀ q : StdSimplex ℝ (Fin 2), 0 ≤ payoff (fun _ => 1) x q) ∧
      payoff (fun _ => 1) x (inverseWeightLottery _ (fun _ => zero_lt_one) S hs) = 0 := by
  obtain ⟨least, x, hx, guard, opt⟩ := value_and_saddle (E := Fin 2) (fun _ => 0) rfl
    (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => 1) (fun _ => zero_lt_one)
  obtain ⟨T, _, hval⟩ := least.1
  simp only [zero_div] at hval
  rw [← hval] at guard opt
  exact ⟨x, hx, guard, (opt S hs (zero_div _)).1⟩

end MathlibExtTest.WeightedPolymatroidGame
