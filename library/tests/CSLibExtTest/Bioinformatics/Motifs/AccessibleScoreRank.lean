/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.AccessibleScoreRank

/-!
# Tests of the rank search

Binary search on ranks over a nonincreasing sequence of scores.
-/

open Cslib.Bioinformatics.Motifs.PWM WantedExt.Biology.AccessibleScoreWanted

-- The scores `10 - k` at the ranks `1, …, 4` are `9, 8, 7, 6`: `7` is found, `5` is not.
example : searchRanks (fun k => (10 : ℤ) - k) 7 3 1 4 = true := by decide

example : searchRanks (fun k => (10 : ℤ) - k) 5 3 1 4 = false := by decide

-- Fuel `m + 1` suffices for the `2 ^ m` ranks.
example : searchRanks (fun k => (10 : ℤ) - k) 6 3 1 4 = true := by decide

-- The tail count of the empty matrix: the single word scores `0`.
example : tailCount (fun (_ : Fin 0) (_ : Bool) => (0 : ℤ)) 0 = 1 := by
  simp [tailCount, score]

example : tailCount (fun (_ : Fin 0) (_ : Bool) => (0 : ℤ)) 1 = 0 := by
  simp [tailCount, score]
