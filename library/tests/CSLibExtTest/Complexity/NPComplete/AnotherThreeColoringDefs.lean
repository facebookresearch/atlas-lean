/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AnotherThreeColoringDefs

/-!
# Input checks for ANOTHER 3-COLORING
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring

example (i : AnotherThreeColoringInstance) :
    anotherThreeColoringDec (bitEncode i) = true ↔ WellFormed i ∧ AnotherThreeColoringFeasible i := by
  simp [anotherThreeColoringDec, bitDecode_bitEncode]

example : anotherThreeColoringDec [true] = false := by
  have h : bitDecode (α := AnotherThreeColoringInstance) [true] = none := rfl
  simp [anotherThreeColoringDec, h]

-- Two orientations of one edge are invalid, even when its endpoint colors differ.
example : ¬ WellFormed (2, [(0, 1), (1, 0)], [0, 1]) := by
  intro h
  exact (h.1.2 (0, 1) (by simp)).2.2.2 (by simp)

-- Neither reducing an out-of-range color modulo three nor defaulting a missing entry to zero
-- makes the instance valid.
example : ¬ WellFormed (2, [], [3, 1]) ∧ ¬ WellFormed (2, [], [0]) := by
  exact ⟨fun h => (Nat.lt_irrefl 3) (h.2.2.1 3 (by simp)), fun h => absurd h.2.1 (by decide)⟩

example : ¬ WellFormed (2, [(1, 0)], [2, 2]) := by
  intro h
  exact h.2.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨by decide, Or.inr (by simp)⟩ rfl
