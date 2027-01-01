/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoDirRecognitionHardness
import CSLibExt.Complexity.NPComplete.TwoDirRecognitionMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to recognition of 2-DIR graphs: tests

The reduction sends a single edge to a feasible instance, and the complete bipartite graph `K₅,₅`
without the five edges that join equal numbers to an infeasible one. Malformed instances go to a
malformed instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoDirRecognitionHardness

open MetaMathlibExt.Complexity.NPComplete TwoDirRecognition
open GridIntersectionGraphRecognition (GridIntersectionGraphRecognitionFeasible)
open Cslib.Complexity

-- The copies of the two ends of an edge form a four-cycle.
example : convert (1, 1, [(0, 0)]) = (4, [(0, 2), (0, 3), (1, 2), (1, 3)]) := by decide

-- Vertices on no edge are counted, not listed.
example : convert (1000000, 1000000, [(2, 1)]) =
    (4000000, [(4, 2000002), (4, 2000003), (5, 2000002), (5, 2000003)]) := by decide

-- A repeated edge, and an end out of range on either side.
example : convert (1, 1, [(0, 0), (0, 0)]) = (0, [(0, 0)]) := by decide
example : convert (1, 1, [(1, 0)]) = (0, [(0, 0)]) := by decide
example : convert (1, 1, [(0, 1)]) = (0, [(0, 0)]) := by decide

-- Adjacency alone does not make two segments perpendicular: here both are horizontal.
example : ∃ A B : Box, Axial A ∧ Axial B ∧ Meets A B ∧ A.1.2 = A.2.2 ∧ B.1.2 = B.2.2 :=
  ⟨((0, 0), (2, 0)), ((1, 0), (3, 0)), by simp [Axial, Meets, Prod.lt_iff]⟩

-- A yes-instance. Two point segments at the origin draw the single edge; its image has four
-- vertices.
example : WellFormed (convert (1, 1, [(0, 0)])) ∧
    TwoDirRecognitionFeasible (convert (1, 1, [(0, 0)])) :=
  (convert_iff _).mp ⟨by simp [GridIntersectionGraphRecognition.WellFormed],
    fun _ => (0, 0, 0), fun _ => (0, 0, 0), by simp⟩

-- `K₅,₅` without the edges that join equal numbers.
private def crown : List (ℕ × ℕ) :=
  (List.range 5 ×ˢ List.range 5).filter fun e => decide (e.1 ≠ e.2)

-- A segment misses its partner on one of four sides. Two of the five pairs miss each other on the
-- same side, which leaves no room for the two crossings between these pairs.
private theorem not_feasible_crown : ¬GridIntersectionGraphRecognitionFeasible (5, 5, crown) := by
  rintro ⟨h, v, -, -, -, -, cr⟩
  change Fin 5 → _ at h v
  have cr (i j : Fin 5) : i ≠ j ↔ _ := .trans (by simp [crown, Fin.ext_iff]) (cr i j)
  let side (i : Fin 5) : Fin 4 :=
    if (v i).1 < (h i).2.1 then 0 else if (h i).2.2 < (v i).1 then 1 else
      if (h i).1 < (v i).2.1 then 2 else 3
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt side (by simp)
  have := (cr i i).not.mp (by simp)
  have := (cr j j).not.mp (by simp)
  have := (cr i j).mp ne
  have := (cr j i).mp ne.symm
  unfold side at e
  split_ifs at e <;> omega

example : WellFormed (convert (5, 5, crown)) ∧
    ¬TwoDirRecognitionFeasible (convert (5, 5, crown)) := by
  have hw : WellFormed (convert (5, 5, crown)) := ⟨by decide +kernel, by decide +kernel⟩
  exact ⟨hw, fun h => not_feasible_crown ((convert_iff _).mpr ⟨hw, h⟩).2⟩

-- Together with membership in NP, recognition of 2-DIR graphs is NP-complete.
example : NPComplete twoDirRecognitionDec :=
  .mk twoDirRecognition_mem_NP
    (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_twoDirRecognition)

end CSLibExtTest.Complexity.NPComplete.TwoDirRecognitionHardness
