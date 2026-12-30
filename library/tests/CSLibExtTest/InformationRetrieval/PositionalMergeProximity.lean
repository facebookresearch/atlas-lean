/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.PositionalMergeProximity

/-!
# Tests for the positional merge on proximity queries
-/

namespace Cslib.InformationRetrieval

-- Entries enter the window from the right and leave it on the left; both bounds are inclusive.
example : proximityWindows 2 [1, 4, 9] [] [2, 3, 6, 8, 11, 12] =
    [(1, [2, 3]), (4, [2, 3, 6]), (9, [8, 11])] := by decide

-- An entry smaller than every window is appended and dropped in one step.
example : proximityWindows 1 [7] [] [1, 2, 8] = [(7, [8])] := by decide

example : proximityWindows 1 [] [] [1, 2] = [] := by decide
example : proximityWindows 1 [1, 2] [] [] = [(1, []), (2, [])] := by decide

private def docs : TermListCollection 5 ℕ
  | 0 => [1, 0, 2, 2]
  | 1 => [1, 1]
  | 2 => [1, 0, 0, 2]
  | 3 => []
  | _ => [2, 1]

-- Documents 1 and 5 match in opposite orders; document 3 has both terms but too far apart.
example : proximityTriples 2 (docs.positionalIndex 1) (docs.positionalIndex 2) =
    [(1, 1, 3), (5, 2, 1)] := by cbv
example : proximityDocuments 2 (docs.positionalIndex 1) (docs.positionalIndex 2) = [1, 5] := by
  cbv
example : proximityDocuments 3 (docs.positionalIndex 1) (docs.positionalIndex 2) = [1, 3, 5] := by
  cbv

-- With equal terms a position is paired with itself, so every document with the term matches.
example : proximityTriples 1 (docs.positionalIndex 1) (docs.positionalIndex 1) =
    [(1, 1, 1), (2, 1, 1), (2, 1, 2), (2, 2, 1), (2, 2, 2), (3, 1, 1), (5, 2, 2)] := by cbv

-- An absent term gives no output.
example : proximityDocuments 1 (docs.positionalIndex 1) (docs.positionalIndex 7) = [] := by cbv

-- The theorem turns the computed output into query answers.
private theorem documents_two :
    proximityDocuments (2 : ℕ+) (docs.positionalIndex 1) (docs.positionalIndex 2) = [1, 5] := by
  cbv

example : docs.matchesProximityQuery 1 2 2 4 := by
  have h := (docs.positionalMerge_answers_proximityQueries 1 2 2).2.2 5
  rw [documents_two] at h
  obtain ⟨d, hd, hmatch⟩ := h.mp (by simp)
  obtain rfl : d = 4 := by omega
  exact hmatch

example : ¬ docs.matchesProximityQuery 1 2 2 2 := fun hmatch => by
  have h := (docs.positionalMerge_answers_proximityQueries 1 2 2).2.2 3
  rw [documents_two] at h
  simpa using h.mpr ⟨2, rfl, hmatch⟩

end Cslib.InformationRetrieval
