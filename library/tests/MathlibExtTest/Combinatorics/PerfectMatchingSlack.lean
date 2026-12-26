/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PerfectMatchingSlack
import Mathlib.Tactic.FinCases

/-! Regression tests for the unshifted perfect-matching slack matrix. -/

open SimpleGraph
open MathlibExt.Combinatorics.PerfectMatchingSlack

namespace PerfectMatchingSlackTest

private def pairs : Finset (Sym2 (Fin 6)) := {s(0, 3), s(1, 4), s(2, 5)}

private def pairsSubgraph : (completeGraph (Fin 6)).Subgraph where
  verts := Set.univ
  Adj v w := s(v, w) ∈ pairs
  adj_sub {v w} h := by
    change v ≠ w
    intro he
    subst w
    fin_cases v <;> (revert h; decide)
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun {v w} h => by rwa [← Sym2.eq_swap (a := v) (b := w)]⟩

private def matching : PerfectMatching 6 := by
  refine ⟨pairsSubgraph, Subgraph.isPerfectMatching_iff.mpr ?_⟩
  intro v
  change ∃! w, s(v, w) ∈ pairs
  fin_cases v <;> unfold ExistsUnique <;> decide

private theorem matching_edges :
    (matching.val.edgeSet : Set (Sym2 (Fin 6))) = ↑pairs := by
  ext e
  induction e using Sym2.ind with
  | mk v w =>
    rw [Subgraph.mem_edgeSet]
    rfl

-- The cut {0,1,2} has all three edges crossing it, giving slack 2, not 3 or 5.
example : slack (.inr ⟨({0, 1, 2} : Finset (Fin 6)), by decide⟩) matching = 2 := by
  classical
  rw [slack_inr, crossingCount_eq_card, matching_edges, Finset.toFinset_coe]
  have card : pairs.card = 3 := by decide
  have filtered : pairs.filter (Crosses (↑({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))) =
      pairs := by
    apply Finset.filter_eq_self.mpr
    intro e he
    simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rw [crosses_mk] <;> decide
  rw [filtered, card]
  norm_num

-- A singleton cut sees only its own edge; its unshifted slack is zero.
example : slack (.inr ⟨({0} : Finset (Fin 6)), by decide⟩) matching = 0 := by
  classical
  rw [slack_inr, crossingCount_eq_card, matching_edges, Finset.toFinset_coe]
  have filtered : pairs.filter (Crosses (↑({0} : Finset (Fin 6)) : Set (Fin 6))) =
      {s(0, 3)} := by
    ext e
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hc⟩
      simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rfl
      · norm_num [crosses_mk] at hc
      · norm_num [crosses_mk] at hc
    · rintro rfl
      refine ⟨by decide, ?_⟩
      norm_num [crosses_mk]
  rw [filtered, Finset.card_singleton]
  norm_num

-- Both edge-row outcomes are independent of the odd-cut calculation.
example : slack (.inl ⟨s(1, 4), (SimpleGraph.mem_edgeSet _).mpr (by decide)⟩) matching = 1 := by
  rw [slack_inl, MathlibExt.Combinatorics.MatchingPolytopeWanted.edgeIncidence, matching_edges]
  exact ite_eq_left (show s((1 : Fin 6), 4) ∈ pairs from by decide)

example : slack (.inl ⟨s(0, 1), (SimpleGraph.mem_edgeSet _).mpr (by decide)⟩) matching = 0 := by
  rw [slack_inl, MathlibExt.Combinatorics.MatchingPolytopeWanted.edgeIncidence, matching_edges]
  exact ite_eq_right (show s((0 : Fin 6), 1) ∉ pairs from by decide)

-- Even when the matrix has no rows, the rank is positive, rather than zero.
example : psdRank 0 = 1 := by
  have : IsEmpty (SlackRow 0) := ⟨fun row => by
    cases row with
    | inl e => exact e.val.inductionOn fun v _ => Fin.elim0 v
    | inr u =>
      have he : u.val = ∅ := Subsingleton.elim _ _
      simpa [he] using u.property⟩
  refine le_antisymm (psdRank_le Nat.zero_lt_one ?_) (psdRank_spec 0).1
  exact ⟨fun i => isEmptyElim i, fun _ => 0, fun i => isEmptyElim i,
    fun _ => Matrix.PosSemidef.zero, fun i => isEmptyElim i⟩

end PerfectMatchingSlackTest
