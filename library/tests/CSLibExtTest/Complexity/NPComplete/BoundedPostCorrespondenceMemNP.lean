/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedPostCorrespondenceMemNP

/-!
# Tests for bounded Post correspondence and NP membership
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedPostCorrespondenceMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence
open Cslib.Decidability.Post (IsSolution top bottom)

example : boundedPostCorrespondenceDec ∈ Cslib.Complexity.NP := boundedPostCorrespondence_mem_NP

-- Use the first domino twice, then the second. The two words agree only after concatenation.
example : boundedPostCorrespondenceDec (bitEncode
    ((1, [([0], []), ([], [0, 0]), ([0], [0, 0, 0])], 3) : BoundedPostCorrespondenceInstance)) =
    true := by
  simp only [boundedPostCorrespondenceDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [([0], []), ([0], []), ([], [0, 0])], ?_, le_rfl⟩
  unfold IsSolution top bottom
  decide

-- The empty sequence is not a solution, and neither singleton solves this instance.
example : boundedPostCorrespondenceDec (bitEncode
    ((1, [([0], []), ([], [0])], 1) : BoundedPostCorrespondenceInstance)) = false := by
  simp only [boundedPostCorrespondenceDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, s, ⟨hne, hm, he⟩, hl⟩
  match s with
  | [] => exact hne rfl
  | [d] =>
    have hd : d ∈ [([0], []), ([], [0])] := hm d (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp [top, bottom] at he
  | _ :: _ :: _ => simp at hl

-- The top and bottom letters are both 2, but only one payload is canonical.
private def mixed : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ delimit (delimit (delimit (delimit [false]) ++
    delimit [false, true])) ++ bitEncode (1 : ℕ)

example : boundedPostCorrespondenceDec mixed = true := by
  have h : bitDecode (α := BoundedPostCorrespondenceInstance) mixed =
      some (3, [([2], [2])], 1) := by decide +kernel
  simp only [boundedPostCorrespondenceDec, h, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [([2], [2])], by unfold IsSolution top bottom; decide, le_rfl⟩

-- A nonempty sequence may still spell the empty word, even over an empty alphabet.
example : boundedPostCorrespondenceDec (bitEncode
    ((0, [([], [])], 1) : BoundedPostCorrespondenceInstance)) = true := by
  simp only [boundedPostCorrespondenceDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [([], [])], by unfold IsSolution top bottom; decide, le_rfl⟩

-- A match cannot compensate for a bad alphabet or an invalid bound.
example : boundedPostCorrespondenceDec (bitEncode
    ((1, [([1], [1])], 1) : BoundedPostCorrespondenceInstance)) = false := by
  simp [boundedPostCorrespondenceDec, WellFormed]

example : ¬ WellFormed (0, [([], [])], 0) := by unfold WellFormed; decide
example : ¬ WellFormed (0, [([], [])], 2) := by unfold WellFormed; decide

example : boundedPostCorrespondenceDec [true] = false := rfl

end CSLibExtTest.Complexity.NPComplete.BoundedPostCorrespondenceMemNP
