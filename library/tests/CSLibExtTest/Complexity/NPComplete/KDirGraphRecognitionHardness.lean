/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KDirGraphRecognitionHardness
import CSLibExt.Complexity.NPComplete.KDirGraphRecognitionMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to k-DIR GRAPH RECOGNITION: tests

For every fixed `k ≥ 2`, the reduction sends a single edge to a feasible instance and the complete
bipartite graph `K₅,₅` with the edges of one perfect matching removed to an infeasible instance.
Malformed instances map to a malformed instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.KDirGraphRecognitionHardness

open MetaMathlibExt.Complexity.NPComplete KDirGraphRecognition
open GridIntersectionGraphRecognition (GridIntersectionGraphRecognitionFeasible)
open Cslib.Complexity

-- For two slopes, an edge becomes three copies of its right end joined to three of its left end.
example : convert 2 (1, 1, [(0, 0)]) =
    (6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]) := by decide

-- For three slopes, the left end gives two colours: the complete graph on three classes of four.
example : (convert 3 (1, 1, [(0, 0)])).1 = 12 ∧ (convert 3 (1, 1, [(0, 0)])).2.length = 48 := by
  decide +kernel

-- Two edges with the same left end name copies of it, each joined to both right ends. In the
-- two-edge matching, copies belonging to different edges are not joined.
example : (convert 2 (1, 2, [(0, 0), (0, 1)])).2.length = 36 ∧
    (convert 2 (2, 2, [(0, 0), (1, 1)])).2.length = 18 := by decide +kernel

-- A repeated edge and an end out of range.
example : convert 2 (1, 1, [(0, 0), (0, 0)]) = (0, [(0, 0)]) ∧
    convert 2 (1, 1, [(1, 0)]) = (0, [(0, 0)]) := by decide

-- An edge has a grid drawing, so its image has a drawing with `k` slopes.
example (k : ℕ) : KDirGraphRecognitionFeasible k (palette k [(0, 0)]) :=
  of_grid (a := 1) (b := 1) (by simp) ⟨fun _ => (0, 0, 0), fun _ => (0, 0, 0), by simp⟩

-- `K₅,₅` without the edges that join equal numbers, which form a perfect matching.
private def crown : List (ℕ × ℕ) :=
  (List.range 5 ×ˢ List.range 5).filter fun e => decide (e.1 ≠ e.2)

-- Each of the five missing pairs is separated in one of four ways, and no way serves two pairs.
private theorem crown_not_grid : ¬GridIntersectionGraphRecognitionFeasible (5, 5, crown) := by
  rintro ⟨h, v, -, -, -, -, cr⟩
  change Fin 5 → _ at h v
  have cr (i j : Fin 5) : i ≠ j ↔ (h i).2.1 ≤ (v j).1 ∧ (v j).1 ≤ (h i).2.2 ∧
      (v j).2.1 ≤ (h i).1 ∧ (h i).1 ≤ (v j).2.2 := by
    rw [← cr i j]
    simp [crown, Fin.ext_iff]
  let way (i : Fin 5) : Fin 4 := if (v i).1 < (h i).2.1 then 0 else if (h i).2.2 < (v i).1 then 1
    else if (h i).1 < (v i).2.1 then 2 else 3
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt way (by simp)
  have h1 := (cr i i).not.mp (by simp)
  have h2 := (cr j j).not.mp (by simp)
  have h3 := (cr i j).mp ne
  have h4 := (cr j i).mp ne.symm
  unfold way at e
  split_ifs at e <;> omega

example (k : ℕ) (hk : 2 ≤ k) : ¬KDirGraphRecognitionFeasible k (palette k crown) :=
  fun h => crown_not_grid (to_grid hk h)

-- With membership in NP, the problem is NP-complete for every number of slopes from two on.
example (k : ℕ) (hk : 2 ≤ k) : NPComplete (kDirGraphRecognitionDec k) :=
  .mk (kDirGraphRecognition_mem_NP k hk) (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    (satDec_polyManyOneRed_kDirGraphRecognition k hk))

end CSLibExtTest.Complexity.NPComplete.KDirGraphRecognitionHardness
