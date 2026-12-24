/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ArrayPartitionMemNP

/-!
# ARRAY PARTITION NP membership tests

The tests decide the `3 × 3` array with the entries `1, …, 9` and two parts per side, with the
bound `15` (accepted by a single choice of cuts) and the bound `14` (rejected), and they extract
from the theorem the verifier that NP membership provides, as the tests of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` do.
-/

namespace CSLibExtTest.Complexity.NPComplete.ArrayPartitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ArrayPartition

-- The array with the rows `1, 2, 3`, `4, 5, 6` and `7, 8, 9`, two parts per side and the bound
-- `K`. Cutting after the first or the second row and after the first or the second column gives
-- the largest block sums `28`, `24`, `17` and `15`.
private abbrev grid (K : ℕ) : ArrayPartitionInstance := ([[1, 2, 3], [4, 5, 6], [7, 8, 9]], 2, K)

-- The cuts after the second row and the second column give the block sums `12`, `9`, `15`, `9`.
private theorem grid_accepted : arrayPartitionDec (bitEncode (grid 15)) = true := by
  have hw : WellFormed (grid 15) := by unfold WellFormed; decide
  have hf : ArrayPartitionFeasible (grid 15) :=
    ⟨[0, 2, 3], [0, 2, 3], by unfold IsDividers; decide, by unfold IsDividers; decide, by decide⟩
  simp [arrayPartitionDec, bitDecode_bitEncode, hw, hf]

-- With the bound `14`, each of the four choices of cuts has a block of sum more than `14`.
private theorem grid_rejected : arrayPartitionDec (bitEncode (grid 14)) = false := by
  have hf : ¬ ArrayPartitionFeasible (grid 14) := by
    rintro ⟨h, v, ⟨hhl, hh0, hh2, hhlt⟩, ⟨hvl, hv0, hv2, hvlt⟩, hb⟩
    match h, v, hhl, hvl with
    | [a, b, c], [d, e, f], _, _ =>
      have h₁ := hhlt 0 (by decide)
      have h₂ := hhlt 1 (by decide)
      have h₃ := hvlt 0 (by decide)
      have h₄ := hvlt 1 (by decide)
      simp at hh0 hh2 hv0 hv2 h₁ h₂ h₃ h₄
      subst hh0 hh2 hv0 hv2
      obtain rfl | rfl : b = 1 ∨ b = 2 := by omega
      all_goals obtain rfl | rfl : e = 1 ∨ e = 2 := by omega
      all_goals revert hb; decide
  simp [arrayPartitionDec, bitDecode_bitEncode, hf]

-- The verifier that NP membership provides accepts some short certificate for the bound `15`
-- and rejects every short certificate for the bound `14`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (grid 15)).length ∧
      R (bitEncode (grid 15), w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode (grid 14)).length →
      R (bitEncode (grid 14), w) = false := by
  obtain ⟨p, R, hR, h⟩ := arrayPartition_mem_NP
  refine ⟨p, R, hR, (h _).mp grid_accepted, fun w hw => Bool.eq_false_iff.mpr fun hr => ?_⟩
  simpa [grid_rejected] using (h _).mpr ⟨w, hw, hr⟩

end CSLibExtTest.Complexity.NPComplete.ArrayPartitionMemNP
