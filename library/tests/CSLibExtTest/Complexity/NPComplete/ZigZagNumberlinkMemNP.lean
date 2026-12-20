/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ZigZagNumberlinkMemNP

/-!
# Tests for the Zig-Zag Numberlink verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.ZigZagNumberlink

-- Both orientations of the single edge, with both squares owned by the same terminal pair.
example : accepts [[7, 7]] ([0, 1, 2], [[(0, 0), (0, 0)]],
    [[(0, 0), (0, 1)], [(0, 1), (0, 0)]]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold shape closed
    decide
  · dsimp only [paired, someCell, every, inside]
    decide
  · dsimp only [someCell, every, inside]
    decide
  · simp [every, inside, rows, cols, entry]
    refine ⟨.inl ?_, .inr ?_⟩ <;> unfold route every inside neighbors <;> decide

-- A missing index cannot be used to hide a column.
example : ¬ shape [[7, 0, 7]] [0, 1, 3] := by
  unfold shape closed
  decide

-- Alternating back and forth covers both squares and uses legal steps, but is not simple.
example : ¬ route [[7, 7]] [0, 1, 2, 3] [[(0, 0), (0, 0)]] (0, 0) (0, 1)
    [(0, 0), (0, 1), (0, 0), (0, 1)] := by
  unfold route every inside neighbors
  decide

-- An edge alone cannot cover the third square assigned to this pair.
example : ¬ route [[7, 7, 0]] [0, 1, 2, 3] [[(0, 0), (0, 0), (0, 0)]] (0, 0) (0, 1)
    [(0, 0), (0, 1)] := by
  unfold route every inside neighbors
  decide

-- A diagonal is not a grid step.
example : ¬ neighbors (0, 0) (1, 1) := by unfold neighbors; decide

-- A truncated frame cannot have even a short accepting certificate.
example : ∃ (p : Polynomial ℕ) (v : Bits × Bits → Bool), ComplexityTheory.IsPolyTime v ∧
    ∀ y : Bits, y.length ≤ p.eval 1 → v ([true], y) = false := by
  obtain ⟨p, v, hv, he⟩ := zigZagNumberlink_mem_NP
  refine ⟨p, v, hv, fun y hy => Bool.eq_false_iff.mpr fun ha => ?_⟩
  have bad := (he [true]).mpr ⟨y, hy, ha⟩
  have hd : BitstringEncoding.bitDecode (α := Board) [true] = none := rfl
  simp [zigZagNumberlinkDec, hd] at bad

end MetaMathlibExt.Complexity.NPComplete.ZigZagNumberlink
