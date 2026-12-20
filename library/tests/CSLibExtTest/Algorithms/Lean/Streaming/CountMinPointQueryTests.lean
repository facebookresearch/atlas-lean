/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Streaming.CountMinPointQuery

/-!
# Finite Count-Min examples
-/

open Cslib.Algorithms.Lean.CountMin

private def stream : List (Fin 2 × ℕ) := [(0, 2), (1, 7), (0, 3)]

example : weightedFreq stream 0 = 5 ∧ weightedFreq stream 1 = 7 := by decide

/-- Of two equally likely rows, one separates the input keys and the other collides them. -/
private def rows (s : Bool) (x : Fin 2) : Fin 2 := if s then x else 0

example : Cslib.Algorithms.Lean.UniversalHashing.IsUniversalOn Finset.univ rows := by
  unfold Cslib.Algorithms.Lean.UniversalHashing.IsUniversalOn
  decide +kernel

example : seededEstimate (by decide : 0 < 2) rows (fun _ => false) (weightedFreq stream) 0 = 12 ∧
    seededEstimate (by decide : 0 < 2) rows (fun i => i == 1) (weightedFreq stream) 0 = 5 := by
  decide +kernel

-- Out of four independent seed pairs exactly one has positive excess. If the same seed is
-- reused in both rows then two of the four pairs fail, illustrating why independence matters.
example : ((Finset.univ : Finset (Fin 2 → Bool)).filter fun v =>
    5 < seededEstimate (by decide : 0 < 2) rows v (weightedFreq stream) 0).card = 1 ∧
    ((Finset.univ : Finset (Fin 2 → Bool)).filter fun v =>
    5 < seededEstimate (by decide : 0 < 2) rows (fun _ => v 0)
      (weightedFreq stream) 0).card = 2 := by
  decide +kernel

-- A nonzero frequency with zero off-query mass cannot be overestimated, even in a collision row.
example : seededEstimate (by decide : 0 < 1) rows (fun _ => false)
    (weightedFreq ([(0, 7)] : List (Fin 2 × ℕ))) 0 = 7 := by decide +kernel

example : tableBits 8 4 2 15 = 38 := by decide +kernel
