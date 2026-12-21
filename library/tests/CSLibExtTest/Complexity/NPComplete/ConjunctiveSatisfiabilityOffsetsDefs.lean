/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityOffsetsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityOffsets

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : ConjunctiveSatisfiabilityOffsetsInstance) :
    conjunctiveSatisfiabilityOffsetsDec (bitEncode i) = true ↔
      WellFormed i ∧ ConjunctiveSatisfiabilityOffsetsFeasible i := by
  simp [conjunctiveSatisfiabilityOffsetsDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : ConjunctiveSatisfiabilityOffsetsInstance)
    (h : ¬ WellFormed i) : conjunctiveSatisfiabilityOffsetsDec (bitEncode i) = false := by
  simp [conjunctiveSatisfiabilityOffsetsDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : conjunctiveSatisfiabilityOffsetsDec [true] = false := by
  have h : bitDecode (α := ConjunctiveSatisfiabilityOffsetsInstance) [true] = none := rfl
  simp [conjunctiveSatisfiabilityOffsetsDec, h]

/-- A term `(u, (p, q))` is `x_u + (p - q)`. -/
example : termValue (fun _ => 5) (0, 1, 3) = 3 := by decide

/-- The relation codes `0` (`≤`), `1` (`>`), `2` (`=`) and `3` (`≠`). -/
example : ClauseHolds (fun _ => 0) ((0, 0, 0), 0, (1, 1, 0)) := by simp [ClauseHolds, termValue]

example : ClauseHolds (fun _ => 0) ((0, 1, 0), 1, (1, 0, 0)) := by simp [ClauseHolds, termValue]

example : ClauseHolds (fun _ => 0) ((0, 1, 1), 2, (1, 0, 0)) := by simp [ClauseHolds, termValue]

example : ClauseHolds (fun _ => 0) ((0, 1, 0), 3, (1, 0, 0)) := by simp [ClauseHolds, termValue]

/-- On equal sides `≤` holds and `>` and `≠` fail, which separates `≤` from `<` and `>` from `≥`. -/
example : ClauseHolds (fun _ => 0) ((0, 1, 0), 0, (1, 1, 0)) := by simp [ClauseHolds, termValue]

example : ¬ ClauseHolds (fun _ => 0) ((0, 1, 0), 1, (1, 1, 0)) := by
  simp [ClauseHolds, termValue]

example : ¬ ClauseHolds (fun _ => 0) ((0, 1, 0), 3, (1, 1, 0)) := by
  simp [ClauseHolds, termValue]

/-- `x₀ ≤ x₁` holds with both variables `0`. -/
example : conjunctiveSatisfiabilityOffsetsDec (bitEncode (2, [((0, 0, 0), 0, (1, 0, 0))])) =
    true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => 0, by
    simp [ClauseHolds, termValue]⟩

/-- `x₀ > x₀ + 0` fails under every assignment. -/
example : ¬ ConjunctiveSatisfiabilityOffsetsFeasible (1, [((0, 0, 0), 1, (0, 0, 0))]) := by
  rintro ⟨σ, h⟩
  have := h _ (List.mem_singleton_self _)
  simp [ClauseHolds, termValue] at this

/-- The relation code `4` is malformed, so the instance is rejected. -/
example : conjunctiveSatisfiabilityOffsetsDec (bitEncode (2, [((0, 0, 0), 4, (1, 0, 0))])) =
    false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityOffsets
