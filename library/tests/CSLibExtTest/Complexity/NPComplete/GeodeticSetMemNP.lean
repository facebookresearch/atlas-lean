/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GeodeticSetMemNP

/-! # Tests for the GEODETIC SET certificate -/

namespace CSLibExtTest.Complexity.NPComplete.GeodeticSetMemNP

open MetaMathlibExt.Complexity.NPComplete.GeodeticSet
open MetaMathlibExt.BitstringEncoding

example : geodeticSetDec ∈ Cslib.Complexity.NP := geodeticSet_mem_NP

-- A singleton needs no edge and may use the same endpoint twice.
example : Accept (1, [], 1) ([], [0], [0], [(0, 0, 0)]) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · unfold Enumerates
    decide
  · unfold Levels JoinedByEdge
    decide
  · unfold Covers
    decide

-- The two endpoints of a path cover its middle vertex.
private abbrev pathLevels : Table :=
  [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 1), (1, 1, 0),
   (1, 2, 1), (2, 0, 2), (2, 1, 1), (2, 2, 0)]

example : Levels 3 [(0, 1), (1, 2)] [0, 1, 2] pathLevels := by
  unfold Levels JoinedByEdge
  decide

example : Covers [0, 2] [0, 1, 2] pathLevels := by
  unfold Covers
  decide

-- The predecessor checks alone would still pass after adding the shortcut.
example : ¬ Levels 3 [(0, 1), (1, 2), (0, 2)] [0, 1, 2] pathLevels := by
  unfold Levels JoinedByEdge
  decide

-- Even a binary vertex count much larger than the enumeration cannot hide missing vertices.
example : ¬ Enumerates 1000000 [0, 1, 3] := by
  unfold Enumerates
  decide

-- Ill-framed inputs have no witness for the verifier furnished by the NP proof.
example : ∃ (p : Polynomial ℕ) (f : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    (∀ x, geodeticSetDec x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
      f (x, w) = true) ∧ ∀ w : List Bool, w.length ≤ p.eval 1 → f ([true], w) = false := by
  obtain ⟨p, f, hf, h⟩ := geodeticSet_mem_NP
  refine ⟨p, f, hf, h, fun w hw => Bool.eq_false_iff.mpr fun he => ?_⟩
  have hbad : bitDecode (α := GeodeticSetInstance) [true] = none := by decide
  have := (h [true]).mpr ⟨w, hw, he⟩
  simp [geodeticSetDec, hbad] at this

end CSLibExtTest.Complexity.NPComplete.GeodeticSetMemNP
