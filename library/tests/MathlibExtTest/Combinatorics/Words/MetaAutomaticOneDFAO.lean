/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticOneDFAO

namespace MetaMathlibExt

private def testStep (q d : ℕ) : ℕ :=
  ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD q []).getD d 0

-- The defining recurrence with initial values 0 and 1 gives these outputs.
-- The words visit all four states and distinguish the two digit orders.
example :
    [0, 1, 2, 3, 6, 7, 14, 25].map (fun n =>
      decide (((Nat.digits 4 n).reverse.foldl testStep 0) % 2 = 1)) =
    [false, true, true, false, true, false, false, false] := by decide

-- Check the table against the sequence using only its public balance and recurrence theorems.
example :
    [2, 3, 8, 9, 13].map (fun n =>
      decide (((Nat.digits 4 n).reverse.foldl testStep 0) % 2 = 1)) =
    [2, 3, 8, 9, 13].map metaAutomaticOne := by
  have h2 : metaAutomaticOne 2 = true := by
    have h := metaAutomaticOne_balanced 0
    have r := (metaAutomaticOne_rec 0).2.2.1
    cases h0 : metaAutomaticOne 0 <;> cases h1 : metaAutomaticOne 1 <;> simp_all
  have h3 : metaAutomaticOne 3 = false := by
    have h := (metaAutomaticOne_rec 0).2.2.2
    rw [← (metaAutomaticOne_rec 0).2.2.1] at h
    simpa [h2] using h
  have h8 : metaAutomaticOne 8 = true := ((metaAutomaticOne_rec 2).1 (by decide)).trans h2
  have h9 : metaAutomaticOne 9 = false := by
    simpa [h2] using (metaAutomaticOne_rec 2).2.1 (by decide)
  have h13 : metaAutomaticOne 13 = true := by
    simpa [h3] using (metaAutomaticOne_rec 3).2.1 (by decide)
  simp only [List.map_cons, List.map_nil, h2, h3, h8, h9, h13]
  decide

-- The LSD words for zero and six give the recurrence's values even with high zero padding.
example :
    ([[], [0, 0], [2, 1], [2, 1, 0, 0]] : List (List ℕ)).map (fun ds =>
      decide (ds.foldr (fun d q => testStep q d) 0 % 2 = 1)) =
    [false, false, true, true] := by decide

example : IsKAutomaticSequence 4 metaAutomaticOne := metaAutomaticOne_dfao.1

-- The MSD word `12` ends in state 3; reading `21` instead would end in state 2.
example : metaAutomaticOne 6 = true := by
  rw [metaAutomaticOne_dfao.2 6]
  decide

end MetaMathlibExt
