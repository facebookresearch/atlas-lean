/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RectilinearPictureCompressionDefs

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPictureCompression

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RectilinearPictureCompressionInstance) :
    rectilinearPictureCompressionDec (bitEncode i) = true ↔ WellFormed i ∧ RectilinearPictureCompressionFeasible i := by
  simp [rectilinearPictureCompressionDec, bitDecode_bitEncode]

/-- One black pixel is covered by one degenerate rectangle. -/
example :
    rectilinearPictureCompressionDec
        (bitEncode (([[true]], 1) : RectilinearPictureCompressionInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [(0, 0, 0, 0)], by simp, by simp,
    by decide⟩

/-- A black pixel needs a rectangle, so the bound `0` fails. -/
example :
    WellFormed (([[true]], 1) : RectilinearPictureCompressionInstance) ∧
      rectilinearPictureCompressionDec
        (bitEncode (([[true]], 0) : RectilinearPictureCompressionInstance)) = false := by
  have hw : ¬ WellFormed (([[true]], 0) : RectilinearPictureCompressionInstance) := by
    unfold WellFormed; decide
  refine ⟨by unfold WellFormed; decide, by
    simp [rectilinearPictureCompressionDec, bitDecode_bitEncode, hw]⟩

/-- A black pixel with the bound `1` but no matching rectangle is not covered. -/
example :
    ¬ (∀ a < 1, ∀ b < 1, (entry [[true]] a b = true ↔
      ∃ r ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), r.1 ≤ a ∧ a ≤ r.2.1 ∧ r.2.2.1 ≤ b ∧ b ≤ r.2.2.2)) := by
  decide

/-- `entry` reads missing pixels of a ragged matrix as white. -/
example : entry [[true], []] 1 0 = false ∧ entry [[true]] 0 1 = false := by decide

/-- A ragged matrix is malformed, although its pixels are covered. -/
example :
    RectilinearPictureCompressionFeasible (([[true, false], [true]], 1) :
        RectilinearPictureCompressionInstance) ∧
      rectilinearPictureCompressionDec
        (bitEncode (([[true, false], [true]], 1) : RectilinearPictureCompressionInstance)) =
          false := by
  have hw : ¬ WellFormed (([[true, false], [true]], 1) : RectilinearPictureCompressionInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[(0, 1, 0, 0)], by simp, by simp, by decide⟩,
    by simp [rectilinearPictureCompressionDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : rectilinearPictureCompressionDec [true] = false := by
  have h : bitDecode (α := RectilinearPictureCompressionInstance) [true] = none := rfl
  simp [rectilinearPictureCompressionDec, h]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPictureCompression
