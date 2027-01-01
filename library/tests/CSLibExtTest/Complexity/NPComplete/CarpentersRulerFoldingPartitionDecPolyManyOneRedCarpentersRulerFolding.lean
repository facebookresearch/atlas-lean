/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CarpentersRulerFoldingPartitionDecPolyManyOneRedCarpentersRulerFolding

/-!
# Tests for the PARTITION reduction

The tests apply
`MetaMathlibExt.Complexity.NPComplete.CarpentersRulerFolding.partitionDec_polyManyOneRed_carpentersRulerFolding`
to feasible and infeasible positive instances, empty and zero-containing instances, and malformed
framing. They also check that a zero final position does not keep every pair of joints within the
longest link length.

## References

* J. Hopcroft, D. Joseph and S. Whitesides, "On the movement of robot arms in 2-dimensional bounded
  regions", SIAM Journal on Computing 14 (1985), 315-333, doi:10.1137/0214025.
* J. Hopcroft, D. Joseph and S. Whitesides, "Movement problems for 2-dimensional linkages",
  SIAM Journal on Computing 13(3) (1984), 610–629, doi:10.1137/0213038.
* [G. Călinescu and A. Dumitrescu, *The carpenter's ruler folding problem*
  (Combinatorial and Computational Geometry, MSRI Publications 52, 2005,
  155–166)][calinescuDumitrescu2005]
-/

namespace CSLibExtTest.Complexity.NPComplete.CarpentersRulerFoldingPartitionDecPolyManyOneRedCarpentersRulerFolding

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Partition
open MetaMathlibExt.Complexity.NPComplete.CarpentersRulerFolding

example : ∃ f : List Bool → List Bool,
    ComplexityTheory.IsPolyTime f ∧
      carpentersRulerFoldingDec (f (bitEncode ([1, 1] : List ℕ))) = true ∧
      carpentersRulerFoldingDec (f (bitEncode ([1, 3] : List ℕ))) = false ∧
      carpentersRulerFoldingDec (f (bitEncode ([] : List ℕ))) = true ∧
      carpentersRulerFoldingDec (f (bitEncode ([0, 2, 2] : List ℕ))) = true ∧
      carpentersRulerFoldingDec (f (bitEncode ([0, 0] : List ℕ))) = true ∧
      carpentersRulerFoldingDec (f [true]) = false := by
  obtain ⟨f, hf, he⟩ := partitionDec_polyManyOneRed_carpentersRulerFolding
  have hy : PartitionFeasible [1, 1] := ⟨[1], by decide, by decide⟩
  have hn : ¬PartitionFeasible [1, 3] := by
    rintro ⟨s, hs, hsum⟩
    rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
    · rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
      · simp at hs
        subst s
        simp at hsum
      · simp at hr
        subst r
        simp at hsum
    · rcases List.sublist_cons_iff.mp hr with hr | ⟨q, rfl, hq⟩
      · simp at hr
        subst r
        simp at hsum
      · simp at hq
        subst q
        simp at hsum
  have hempty : PartitionFeasible [] := ⟨[], .slnil, rfl⟩
  have hz : PartitionFeasible [0, 2, 2] := ⟨[2], by decide, by decide⟩
  have hzz : PartitionFeasible [0, 0] := ⟨[], List.nil_sublist _, rfl⟩
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← he]
    exact (partitionDec_bitEncode _).2 hy
  · rw [← he]
    cases hd : partitionDec (bitEncode ([1, 3] : List ℕ)) with
    | false => rfl
    | true => exact False.elim (hn ((partitionDec_bitEncode _).1 hd))
  · rw [← he]
    exact (partitionDec_bitEncode _).2 hempty
  · rw [← he]
    exact (partitionDec_bitEncode _).2 hz
  · rw [← he]
    exact (partitionDec_bitEncode _).2 hzz
  · rw [← he]
    have hd : bitDecode (α := List ℕ) [true] = none := rfl
    simp [partitionDec, hd]

example : jointPos [1, 1, 1, 1] [true, true, false, false] 4 = 0 ∧
    ¬(∀ j ≤ 4, ∀ j' ≤ 4,
      jointPos [1, 1, 1, 1] [true, true, false, false] j -
        jointPos [1, 1, 1, 1] [true, true, false, false] j' ≤ (1 : ℤ)) := by
  constructor
  · decide
  · intro h
    have hh := h 2 (by decide) 0 (by decide)
    exact (by decide : ¬(jointPos [1, 1, 1, 1] [true, true, false, false] 2 -
      jointPos [1, 1, 1, 1] [true, true, false, false] 0 ≤ (1 : ℤ))) hh

end CSLibExtTest.Complexity.NPComplete.CarpentersRulerFoldingPartitionDecPolyManyOneRedCarpentersRulerFolding
