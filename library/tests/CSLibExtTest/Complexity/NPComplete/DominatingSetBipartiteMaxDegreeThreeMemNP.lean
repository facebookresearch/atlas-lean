/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThreeMemNP

/-! # Tests for the sparse dominating set verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree

open MetaMathlibExt.BitstringEncoding DominatingSet

example : dominatingSetBipartiteMaxDegreeThreeDec ∈ Cslib.Complexity.NP :=
  dominatingSetBipartiteMaxDegreeThree_mem_NP

-- The centre occurs in both columns. All three leaves can be excluded.
example : verify (bitEncode ((4, [(0, 1), (2, 0), (0, 3)], 1) : DominatingSetInstance),
    bitEncode (([(0, 1), (1, 0), (0, 1)], [0, 2, 0], [1, 0, 3], [1, 2, 3]) : Certificate)) =
    true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  refine ⟨by decide, by decide, rfl, rfl, ?_, by decide, ?_, rfl⟩
  · intro a
    by_cases h : a ∈ ([0, 2, 0] ++ [1, 0, 3] : List ℕ)
    · simp at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [List.count_eq_zero_of_not_mem h]
      decide
  · intro a ha
    refine ⟨0, by decide, ?_⟩
    simp at ha
    rcases ha with rfl | rfl | rfl <;> decide

-- Four distinct spokes violate the degree bound even with a valid two-colouring.
example : verify (bitEncode ((5, [(0, 1), (2, 0), (0, 3), (4, 0)], 1) : DominatingSetInstance),
    bitEncode (([(0, 1), (1, 0), (0, 1), (1, 0)], [0, 2, 0, 4], [1, 0, 3, 0],
      [1, 2, 3, 4]) : Certificate)) ≠ true := by
  intro h
  have hd := ((verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)).mp h).2.2.2.2.1 0
  exact absurd hd (by decide)

-- Excluding both endpoints of the only edge leaves neither dominated.
example : ¬ Crosses [(0, 1)] [0, 1] := by
  intro h
  obtain ⟨b, hb, he⟩ := h 0 (by decide)
  simp [arcs] at he
  exact hb (by simp [he])

-- An edgeless graph needs no certificate entries, regardless of the binary vertex count.
example : verify (bitEncode ((2 ^ 40, [], 2 ^ 40) : DominatingSetInstance),
    bitEncode (([], [], [], []) : Certificate)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  exact ⟨by decide, by decide, rfl, rfl, by simp, by decide, by simp [Crosses], rfl⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree
