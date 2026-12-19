/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ContagionProgressiveEquivalence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the equivalence of progressive and nonprogressive contagion

On the path `0 - 1 - 2` with threshold `1/2`, the middle vertex alone is contagious under the
progressive dynamics, while under the best-response dynamics it blinks: the adopters alternate
between `{1}` and `{0, 2}`, so vertex `0` never adopts permanently. The equivalence still gives
a finite set contagious under the best-response dynamics (in the proof, the whole path).

On a single edge with threshold `2`, both vertices together are contagious under the progressive
dynamics, but no set is under the best-response dynamics, as no vertex with a neighbor adopts:
the equivalence needs `q ≤ 1`.
-/

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.ContagionProgressiveEquivalence

open MathlibExt.GameTheory.NetworkCoordination

-- The path `0 - 1 - 2`.
private def path3 : SimpleGraph (Fin 3) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

private instance : DecidableRel path3.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

private theorem neighborFinset_zero : path3.neighborFinset 0 = {1} := by decide
private theorem neighborFinset_one : path3.neighborFinset 1 = {0, 2} := by decide
private theorem neighborFinset_two : path3.neighborFinset 2 = {1} := by decide

private theorem degree_zero : path3.degree 0 = 1 := by decide
private theorem degree_one : path3.degree 1 = 2 := by decide
private theorem degree_two : path3.degree 2 = 1 := by decide

-- Adoption is a best response at `v` exactly when twice the adopting neighbors reach the degree.
private theorem mem_bestResponseStep_iff (S : Set (Fin 3)) (v : Fin 3) :
    v ∈ bestResponseStep path3 (1 / 2) S ↔ path3.degree v ≤ 2 * neighborAdopters path3 S v := by
  change (1 / 2 : ℝ) * (path3.degree v : ℝ) ≤ neighborAdopters path3 S v ↔ _
  constructor
  · intro h
    have h' : (path3.degree v : ℝ) ≤ 2 * (neighborAdopters path3 S v : ℝ) := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (path3.degree v : ℝ) ≤ 2 * (neighborAdopters path3 S v : ℝ) := by
      exact_mod_cast h
    linarith

private theorem neighborAdopters_middle :
    neighborAdopters path3 {1} 0 = 1 ∧ neighborAdopters path3 {1} 1 = 0 ∧
      neighborAdopters path3 {1} 2 = 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [neighborAdopters, neighborFinset_zero, neighborFinset_one, neighborFinset_two,
      Finset.filter_insert, Finset.filter_singleton]

private theorem neighborAdopters_ends :
    neighborAdopters path3 {0, 2} 0 = 0 ∧ neighborAdopters path3 {0, 2} 1 = 2 ∧
      neighborAdopters path3 {0, 2} 2 = 0 := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [neighborAdopters, neighborFinset_zero, neighborFinset_one, neighborFinset_two,
      Finset.filter_insert, Finset.filter_singleton]

private theorem step_middle : bestResponseStep path3 (1 / 2) {1} = {0, 2} := by
  ext v
  rw [mem_bestResponseStep_iff]
  obtain ⟨h0, h1, h2⟩ := neighborAdopters_middle
  fin_cases v <;> simp [h0, h1, h2, degree_zero, degree_one, degree_two]

private theorem step_ends : bestResponseStep path3 (1 / 2) {0, 2} = {1} := by
  ext v
  rw [mem_bestResponseStep_iff]
  obtain ⟨h0, h1, h2⟩ := neighborAdopters_ends
  fin_cases v <;> simp [h0, h1, h2, degree_zero, degree_one, degree_two]

-- Under the progressive dynamics the middle vertex alone makes every vertex adopt.
example : IsContagious path3 (1 / 2) ({1} : Set (Fin 3)) := by
  rw [isContagious_iff_eventually_adopts]
  intro v
  refine ⟨1, ?_⟩
  change v ∈ ({1} : Set (Fin 3)) ∪ bestResponseStep path3 (1 / 2) {1}
  rw [step_middle]
  fin_cases v <;> simp

-- Under the best-response dynamics the adopters blink between `{1}` and `{0, 2}`.
private theorem bestResponseAfter_middle (k : ℕ) :
    bestResponseAfter path3 (1 / 2) {1} (2 * k) = {1} ∧
      bestResponseAfter path3 (1 / 2) {1} (2 * k + 1) = {0, 2} := by
  induction k with
  | zero => exact ⟨rfl, step_middle⟩
  | succ k ih =>
    have h2 : bestResponseAfter path3 (1 / 2) {1} (2 * (k + 1)) = {1} := by
      change bestResponseStep path3 (1 / 2) (bestResponseAfter path3 (1 / 2) {1} (2 * k + 1)) =
        {1}
      rw [ih.2, step_ends]
    refine ⟨h2, ?_⟩
    change bestResponseStep path3 (1 / 2) (bestResponseAfter path3 (1 / 2) {1} (2 * (k + 1))) =
      {0, 2}
    rw [h2, step_middle]

-- So the middle vertex alone is not contagious under the best-response dynamics.
example : ¬ IsBestResponseContagious path3 (1 / 2) ({1} : Set (Fin 3)) := by
  intro h
  obtain ⟨n, hn⟩ := h 0
  have h0 := hn (2 * n) (by omega)
  rw [(bestResponseAfter_middle n).1] at h0
  simp at h0

-- The equivalence still gives a finite set contagious under the best-response dynamics.
example : ∃ S : Finset (Fin 3), IsBestResponseContagious path3 (1 / 2) (S : Set (Fin 3)) := by
  refine (exists_isBestResponseContagious_iff_exists_isContagious path3 (by norm_num)).2
    ⟨{1}, ?_⟩
  rw [Finset.coe_singleton, isContagious_iff_eventually_adopts]
  intro v
  refine ⟨1, ?_⟩
  change v ∈ ({1} : Set (Fin 3)) ∪ bestResponseStep path3 (1 / 2) {1}
  rw [step_middle]
  fin_cases v <;> simp

/-! ### The threshold `q ≤ 1` is needed -/

-- On a single edge with `q = 2`, both vertices together are contagious under the progressive
-- dynamics, but no finite set is under the best-response dynamics.
example : (∃ S : Finset (Fin 2), IsContagious (⊤ : SimpleGraph (Fin 2)) 2 (S : Set (Fin 2))) ∧
    ¬ ∃ S : Finset (Fin 2),
      IsBestResponseContagious (⊤ : SimpleGraph (Fin 2)) 2 (S : Set (Fin 2)) := by
  refine ⟨⟨Finset.univ, ?_⟩, ?_⟩
  · rw [isContagious_iff_eventually_adopts]
    exact fun v => ⟨0, by simp [adoptersAfter]⟩
  · rintro ⟨S, hS⟩
    obtain ⟨n, hn⟩ := hS 0
    have h := hn (n + 1) (Nat.le_succ n)
    change (2 : ℝ) * ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ) ≤
      neighborAdopters (⊤ : SimpleGraph (Fin 2)) (bestResponseAfter ⊤ 2 S n) 0 at h
    have hdeg : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
    have hle : neighborAdopters (⊤ : SimpleGraph (Fin 2)) (bestResponseAfter ⊤ 2 S n) 0 ≤ 1 := by
      classical
      unfold neighborAdopters
      calc _ ≤ ((⊤ : SimpleGraph (Fin 2)).neighborFinset 0).card := Finset.card_filter_le _ _
        _ = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
    rw [hdeg] at h
    have : (neighborAdopters (⊤ : SimpleGraph (Fin 2)) (bestResponseAfter ⊤ 2 S n) 0 : ℝ) ≤ 1 := by
      exact_mod_cast hle
    norm_num at h
    linarith

end MathlibExtTest.GameTheory.ContagionProgressiveEquivalence
