/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FictitiousPlay.IteratedDeletion
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-! # Tests for fictitious play and iterated strict deletion

* The game with row payoffs $(1, 0, 4), (2, 3, 0), (0, 1, 1)$ and column payoffs
  $(5, 0, 2), (0, 5, 2), (3, 3, 2)$: the third column and the third row are each beaten by an even
  mixture of the other two but by neither alone; then the first row is beaten by the second, and
  then the first column by the second.
* So in every run of fictitious play the third row is played only finitely often, the run is
  eventually the second row against the second column, and their frequencies tend to $1$.

The examples assume only that the run is a run of fictitious play, with positive prior counts and
any rule for ties; every hypothesis of the theorems is proved. -/

namespace MathlibExtTest.GameTheory.FictitiousPlay.IteratedDeletion

open _root_.MathlibExt.GameTheory _root_.MathlibExt.GameTheory.FictitiousPlay
open Finset Convexity

-- Both players choose among three actions.
private abbrev S : Fin 2 → Type := fun _ => Fin 3

-- The row player's payoffs.
private def A : Fin 3 → Fin 3 → ℝ := ![![1, 0, 4], ![2, 3, 0], ![0, 1, 1]]

-- The column player's payoffs.
private def B : Fin 3 → Fin 3 → ℝ := ![![5, 0, 2], ![0, 5, 2], ![3, 3, 2]]

-- Every player has an action.
private theorem hS : ∀ j, Nonempty (S j) := fun _ => ⟨0⟩

-- The strategic game of the two payoff matrices.
private noncomputable abbrev G : StrategicGame (Fin 2) S :=
  (PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS

-- The row player's payoff.
private theorem pay0 (σ : ∀ j, S j) : G.payoff 0 σ = A (σ 0) (σ 1) := by
  rw [PolymatrixGame.toStrategicGame_payoff, (PolymatrixGame.neg_cost_fin_two _ σ).1,
    Equiv.apply_symm_apply]

-- The column player's payoff.
private theorem pay1 (σ : ∀ j, S j) : G.payoff 1 σ = B (σ 0) (σ 1) := by
  rw [PolymatrixGame.toStrategicGame_payoff, (PolymatrixGame.neg_cost_fin_two _ σ).2,
    Equiv.apply_symm_apply]

-- The mixed strategy that plays the first two actions with probability one half each.
private noncomputable def half : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights ![1 / 2, 1 / 2, 0] (by intro a; fin_cases a <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

-- The mixed strategy that plays the second action.
private noncomputable def second : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights ![0, 1, 0] (by intro a; fin_cases a <;> norm_num)
    (by simp [Fin.sum_univ_three])

-- The profile of a row and a column.
private def prof (a c : Fin 3) : ∀ j, S j := (piFinTwoEquiv S).symm (a, c)

-- Round 1: the third column is beaten by `half`, against every row.
private theorem col2_dom : G.IsStrictlyDominatedIn (G.strictDeletionRound 0) 1 2 := by
  refine ⟨half, fun _ _ => trivial, fun σ _ => ?_⟩
  simp only [pay1, Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Fin.sum_univ_three, half, StdSimplex.ofWeights_weights]
  generalize σ 0 = c
  fin_cases c <;> norm_num [B]

-- Round 1: the third row is beaten by `half`, against every column.
private theorem row2_dom : G.IsStrictlyDominatedIn (G.strictDeletionRound 0) 0 2 := by
  refine ⟨half, fun _ _ => trivial, fun σ _ => ?_⟩
  simp only [pay0, Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Fin.sum_univ_three, half, StdSimplex.ofWeights_weights]
  generalize σ 1 = c
  fin_cases c <;> norm_num [A]

-- The first row is beaten by the second, against the first two columns.
private theorem row0_dom (X : ∀ j, Set (S j)) (h1 : (1 : Fin 3) ∈ X 0) (hX : ∀ c ∈ X 1, c ≠ 2) :
    G.IsStrictlyDominatedIn X 0 0 := by
  refine ⟨second, fun b hb => ?_, fun σ hσ => ?_⟩
  · fin_cases b <;> simp_all [second]
  · have hc := hX (σ 1) (hσ 1 (by simp))
    simp only [pay0, Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      Fin.sum_univ_three, second, StdSimplex.ofWeights_weights]
    generalize σ 1 = c at hc
    fin_cases c <;> norm_num [A] at *

-- The first column is beaten by the second, against the second row.
private theorem col0_dom (X : ∀ j, Set (S j)) (h1 : (1 : Fin 3) ∈ X 1) (hX : ∀ c ∈ X 0, c = 1) :
    G.IsStrictlyDominatedIn X 1 0 := by
  refine ⟨second, fun b hb => ?_, fun σ hσ => ?_⟩
  · fin_cases b <;> simp_all [second]
  · have hc := hX (σ 0) (hσ 0 (by simp))
    simp only [pay1, Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      Fin.sum_univ_three, second, StdSimplex.ofWeights_weights, hc]
    norm_num [B]

-- An action that is a best reply, among the surviving ones, to a surviving profile is kept.
private theorem keep {X : ∀ j, Set (S j)} {i : Fin 2} {a : S i} (σ : ∀ j, S j)
    (hσ : ∀ j ∈ Finset.univ.erase i, σ j ∈ X j)
    (hmax : ∀ b ∈ X i, G.payoff i (Function.update σ i b) ≤ G.payoff i (Function.update σ i a)) :
    ¬ G.IsStrictlyDominatedIn X i a :=
  StrategicGame.not_isStrictlyDominatedIn_of_forall_le G σ hσ hmax

-- The payoff of the row player at a profile where it switches, as a matrix entry.
private theorem pay0_update (a c b : Fin 3) :
    G.payoff 0 (Function.update (prof a c) 0 b) = A b c := by
  rw [pay0, Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  simp [prof]

-- The payoff of the column player at a profile where it switches, as a matrix entry.
private theorem pay1_update (a c b : Fin 3) :
    G.payoff 1 (Function.update (prof a c) 1 b) = B a b := by
  rw [pay1, Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  simp [prof]

-- The rows of round 1: the first two.
private theorem round1_row (a : Fin 3) : a ∈ G.strictDeletionRound 1 0 ↔ a ≠ 2 := by
  rw [StrategicGame.mem_strictDeletionRound_succ]
  fin_cases a
  · refine iff_of_true ⟨trivial, keep (prof 0 2) (fun _ _ => trivial) fun b _ => ?_⟩ (by decide)
    rw [pay0_update, pay0_update]; fin_cases b <;> norm_num [A]
  · refine iff_of_true ⟨trivial, keep (prof 1 1) (fun _ _ => trivial) fun b _ => ?_⟩ (by decide)
    rw [pay0_update, pay0_update]; fin_cases b <;> norm_num [A]
  · exact iff_of_false (fun h => h.2 row2_dom) (by decide)

-- The columns of round 1: the first two.
private theorem round1_col (c : Fin 3) : c ∈ G.strictDeletionRound 1 1 ↔ c ≠ 2 := by
  rw [StrategicGame.mem_strictDeletionRound_succ]
  fin_cases c
  · refine iff_of_true ⟨trivial, keep (prof 0 0) (fun _ _ => trivial) fun b _ => ?_⟩ (by decide)
    rw [pay1_update, pay1_update]; fin_cases b <;> norm_num [B]
  · refine iff_of_true ⟨trivial, keep (prof 1 1) (fun _ _ => trivial) fun b _ => ?_⟩ (by decide)
    rw [pay1_update, pay1_update]; fin_cases b <;> norm_num [B]
  · exact iff_of_false (fun h => h.2 col2_dom) (by decide)

-- The rows of round 2: the second one.
private theorem round2_row (a : Fin 3) : a ∈ G.strictDeletionRound 2 0 ↔ a = 1 := by
  rw [StrategicGame.mem_strictDeletionRound_succ, round1_row]
  fin_cases a
  · refine iff_of_false (fun h => h.2 (row0_dom _ ((round1_row 1).2 (by decide))
      fun c hc => (round1_col c).1 hc)) (by decide)
  · refine iff_of_true ⟨by decide, keep (prof 1 1) (fun j hj => ?_) fun b _ => ?_⟩ rfl
    · have : j = 1 := by fin_cases j <;> simp_all
      subst this
      exact (round1_col 1).2 (by decide)
    · rw [pay0_update, pay0_update]; fin_cases b <;> norm_num [A]
  · exact iff_of_false (fun h => h.1 rfl) (by decide)

-- The columns of round 2: the first two.
private theorem round2_col (c : Fin 3) : c ∈ G.strictDeletionRound 2 1 ↔ c ≠ 2 := by
  rw [StrategicGame.mem_strictDeletionRound_succ, round1_col]
  fin_cases c
  · refine iff_of_true ⟨by decide, keep (prof 0 0) (fun j hj => ?_) fun b _ => ?_⟩ (by decide)
    · have : j = 0 := by fin_cases j <;> simp_all
      subst this
      exact (round1_row 0).2 (by decide)
    · rw [pay1_update, pay1_update]; fin_cases b <;> norm_num [B]
  · refine iff_of_true ⟨by decide, keep (prof 1 1) (fun j hj => ?_) fun b _ => ?_⟩ (by decide)
    · have : j = 0 := by fin_cases j <;> simp_all
      subst this
      exact (round1_row 1).2 (by decide)
    · rw [pay1_update, pay1_update]; fin_cases b <;> norm_num [B]
  · exact iff_of_false (fun h => h.1 rfl) (by decide)

-- Round 3 keeps only the second row.
private theorem round3_row : G.strictDeletionRound 3 0 = {1} := by
  ext a
  rw [Set.mem_singleton_iff, StrategicGame.mem_strictDeletionRound_succ, round2_row]
  constructor
  · exact fun h => h.1
  · rintro rfl
    refine ⟨rfl, keep (prof 1 1) (fun j hj => ?_) fun b hb => ?_⟩
    · have : j = 1 := by fin_cases j <;> simp_all
      subst this
      exact (round2_col 1).2 (by decide)
    · rw [(round2_row b).1 hb]

-- Round 3 keeps only the second column.
private theorem round3_col : G.strictDeletionRound 3 1 = {1} := by
  ext c
  rw [Set.mem_singleton_iff, StrategicGame.mem_strictDeletionRound_succ, round2_col]
  fin_cases c
  · exact iff_of_false (fun h => h.2 (col0_dom _ ((round2_col 1).2 (by decide))
      fun a ha => (round2_row a).1 ha)) (by decide)
  · refine iff_of_true ⟨by decide, keep (prof 1 1) (fun j hj => ?_) fun b _ => ?_⟩ rfl
    · have : j = 0 := by fin_cases j <;> simp_all
      subst this
      exact (round2_row 1).2 rfl
    · rw [pay1_update, pay1_update]; fin_cases b <;> norm_num [B]
  · exact iff_of_false (fun h => h.1 rfl) (by decide)

-- Every run of fictitious play is eventually the second row against the second column.
example (r : Run A B) : ∃ T, ∀ t ≥ T, r.row t = 1 ∧ r.col t = 1 :=
  eventually_eq_of_singleton hS r round3_row round3_col

-- In every run of fictitious play, the second row and the second column have frequencies tending
-- to `1`.
example (r : Run A B) :
    Filter.Tendsto (fun t : ℕ => (#{s ∈ range t | r.row s = 1} : ℝ) / t) Filter.atTop
        (nhds 1) ∧
      Filter.Tendsto (fun t : ℕ => (#{s ∈ range t | r.col s = 1} : ℝ) / t) Filter.atTop
        (nhds 1) :=
  tendsto_frequency_of_singleton hS r round3_row round3_col

-- In every run of fictitious play, the third row is played only finitely often.
example (r : Run A B) : ∃ T, ∀ t ≥ T, r.row t ≠ 2 :=
  eventually_row_ne hS r (k := 1) fun h => (round1_row 2).1 h rfl

end MathlibExtTest.GameTheory.FictitiousPlay.IteratedDeletion
