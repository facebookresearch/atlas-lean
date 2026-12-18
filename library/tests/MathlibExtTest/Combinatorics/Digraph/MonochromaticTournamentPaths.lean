/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.MonochromaticTournamentPaths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

open Digraph

private abbrev targets : Fin 2 → ℕ+ := ![2, 3]

-- With red target two edges and blue target three, six vertices need not suffice.
-- The obstruction supplied by the theorem is itself a transitive tournament.
example : ¬TournamentForcesPaths targets 6 ∧ TournamentForcesPaths targets 7 := by
  simp only [tournamentForcesPaths_iff]
  decide

-- Check the six-vertex extremizer independently. Order the vertices from 0 through 5;
-- color an arc red when it changes blocks of three and blue otherwise. On red paths the
-- block number strictly increases, and on blue paths the position within the block does.
private def six : Digraph (Fin 6) := ⟨(· < ·)⟩

private def paint (u v : Fin 6) (_ : six.Adj u v) : Fin 2 :=
  if u.val / 3 = v.val / 3 then 1 else 0

example : (⊤ : SimpleGraph (Fin 6)).IsOrientation six.Adj ∧
    ∀ i, ∀ p ∈ (six.arcColorClass paint i).paths, p.length ≤ targets i := by
  constructor
  · refine ⟨fun _ _ h => ne_of_lt h, fun _ _ h => ?_⟩
    rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl ⟨h, h.asymm⟩
    · exact Or.inr ⟨h, h.asymm⟩
  · intro i p hp
    have by_rank {k : ℕ} (f : Fin 6 → Fin k)
        (inc : ∀ u v, (six.arcColorClass paint i).Adj u v → f u < f v) : p.length ≤ k := by
      have hc := (List.isChain_map f).2 (hp.1.imp inc)
      simpa using List.Nodup.length_le_card ((List.isChain_iff_pairwise.mp hc).imp ne_of_lt)
    fin_cases i
    · apply by_rank (k := 2) (fun v => ⟨v.val / 3, by omega⟩)
      rintro u v ⟨h, hc⟩
      change u.val < v.val at h
      change u.val / 3 < v.val / 3
      by_cases eq : u.val / 3 = v.val / 3
      · simp [paint, eq] at hc
      · omega
    · apply by_rank (k := 3) (fun v => ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩)
      rintro u v ⟨h, hc⟩
      change u.val < v.val at h
      change u.val % 3 < v.val % 3
      by_cases eq : u.val / 3 = v.val / 3
      · omega
      · simp [paint, eq] at hc

-- The seven-vertex forcing direction is not restricted to transitive orientations.
-- This tournament has the cycle 0 → 3 → 6 → 0.
private def cyclicSeven : Digraph (Fin 7) :=
  ⟨fun u v => 1 ≤ (v.val + 7 - u.val) % 7 ∧ (v.val + 7 - u.val) % 7 ≤ 3⟩

example (c : ∀ u v, cyclicSeven.Adj u v → Fin 2) :
    (cyclicSeven.Adj 0 3 ∧ cyclicSeven.Adj 3 6 ∧ cyclicSeven.Adj 6 0) ∧
      ∃ i, ∃ p ∈ (cyclicSeven.arcColorClass c i).paths, p.length = (targets i : ℕ) + 1 := by
  have hT : (⊤ : SimpleGraph (Fin 7)).IsOrientation cyclicSeven.Adj := by
    unfold SimpleGraph.IsOrientation cyclicSeven
    simp only [SimpleGraph.top_adj]
    decide
  refine ⟨by unfold cyclicSeven; decide, ?_⟩
  exact ((tournamentForcesPaths_iff targets).2 (by rw [Fin.prod_univ_two]; decide)) cyclicSeven hT c
