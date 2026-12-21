/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CographDecomposition
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open SimpleGraph

-- A square on 0,1,2,3 and a separate edge 4--5. The deletion sequence is 0,1,4,2,3,5.
-- The twins of 0 are nonadjacent, those of 4 adjacent. The remaining vertices 3 and 5
-- become twins only after the earlier deletions.
private abbrev squareEdge := SimpleGraph.fromRel (fun i j : Fin 6 =>
  (i < 4 ∧ j < 4 ∧ i.val % 2 ≠ j.val % 2) ∨ (4 ≤ i ∧ 4 ≤ j))

private def label : Fin 6 ↪ ℕ := ⟨![0, 1, 3, 4, 2, 5], by decide +kernel⟩

private lemma certificate : ∀ x, (∃ z, label x < label z) → ∃ y, label x < label y ∧
    ∀ z, label x < label z → z ≠ y → (squareEdge.Adj x z ↔ squareEdge.Adj y z) := by
  decide +kernel

private lemma free : ¬pathGraph 4 ⊴ squareEdge :=
  p4_free_iff_twin_elimination_order.mpr ⟨label, certificate⟩

example : squareEdge.AreTwins 0 2 ∧ ¬squareEdge.Adj 0 2 ∧
    squareEdge.AreTwins 4 5 ∧ squareEdge.Adj 4 5 ∧ ¬squareEdge.AreTwins 3 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | (unfold AreTwins; decide +kernel) | decide +kernel

-- On the four-vertex square, the graph is connected and its complement must split.
private abbrev square : Set (Fin 6) := {x | x < 4}

private instance : DecidablePred (· ∈ square) := fun i => inferInstanceAs (Decidable (i < 4))

example : (squareEdge.induce square).Connected ∧ ¬(squareEdge.induce square)ᶜ.Connected := by
  have paths : ∀ b : Fin 6, b < 4 → 0 = b ∨ squareEdge.Adj 0 b ∨
      ∃ w : Fin 6, w < 4 ∧ squareEdge.Adj 0 w ∧ squareEdge.Adj w b := by decide +kernel
  have con : (squareEdge.induce square).Connected := by
    apply ((squareEdge.induce square).connected_iff_exists_forall_reachable).mpr
    refine ⟨⟨0, by decide⟩, fun b => ?_⟩
    obtain eq | edge | ⟨w, hw, aw, wb⟩ := paths b.val b.property
    · exact (Subtype.ext eq : (⟨0, by decide⟩ : square) = b) ▸ Reachable.rfl
    · exact (show (squareEdge.induce square).Adj ⟨0, by decide⟩ b from edge).reachable
    · exact (show (squareEdge.induce square).Adj ⟨0, by decide⟩ ⟨w,hw⟩ from aw).reachable.trans
        (show (squareEdge.induce square).Adj ⟨w,hw⟩ b from wb).reachable
  have few : 2 ≤ Nat.card square := by rw [Nat.card_eq_fintype_card]; decide
  exact ⟨con, ((p4_free_iff_induced_disconnected_or_compl.mp free) square few).resolve_left
    (not_not.mpr con)⟩

-- Merely checking for twins (or disconnectedness) in the whole graph is insufficient.
-- P₄ plus a separate edge has both properties, but its left component rejects every order.
private abbrev obstruction := pathGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2))

example : ¬obstruction.Connected ∧ obstruction.AreTwins (Sum.inr 0) (Sum.inr 1) ∧
    ¬∃ f : (Fin 4 ⊕ Fin 2) ↪ ℕ, ∀ x, (∃ z, f x < f z) → ∃ y, f x < f y ∧
      ∀ z, f x < f z → z ≠ y → (obstruction.Adj x z ↔ obstruction.Adj y z) := by
  refine ⟨not_connected_sum, ⟨by decide, ?_⟩, ?_⟩
  · rintro (v | v) ne0 ne1
    · simp [obstruction]
    · exact False.elim (by fin_cases v <;> simp_all)
  · exact fun cert => p4_free_iff_twin_elimination_order.mpr cert ⟨Embedding.sumInl⟩
