/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSatDefs

namespace MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : BoundedOccurrenceThreeSatInstance) :
    boundedOccurrenceThreeSatDec (bitEncode i) = true ↔
      WellFormed i ∧ BoundedOccurrenceThreeSatFeasible i := by
  simp [boundedOccurrenceThreeSatDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : BoundedOccurrenceThreeSatInstance)
    (h : ¬ WellFormed i) : boundedOccurrenceThreeSatDec (bitEncode i) = false := by
  simp [boundedOccurrenceThreeSatDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : boundedOccurrenceThreeSatDec [true] = false := by
  have h : bitDecode (α := BoundedOccurrenceThreeSatInstance) [true] = none := rfl
  simp [boundedOccurrenceThreeSatDec, h]

open Cslib.Logic.LegacyPL in
/-- One clause `(x₀ ∨ x₀ ∨ x₀)`: three occurrences of `x₀`, satisfied by `x₀ = true`. -/
example : boundedOccurrenceThreeSatDec (bitEncode (1, [[(0, true), (0, true), (0, true)]])) =
    true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [true], rfl, ?_⟩
  unfold CNF.Satisfies CNFClause.Satisfies CNFLiteral.Satisfies
  decide

/-- Occurrences count with multiplicity across clauses: six occurrences of `x₀` exceed four. -/
example : ¬ WellFormed
    (1, [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]]) := by
  unfold WellFormed; decide

/-- A clause of two literals is malformed, so the instance is rejected. -/
example : boundedOccurrenceThreeSatDec (bitEncode (1, [[(0, true), (0, false)]])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat
