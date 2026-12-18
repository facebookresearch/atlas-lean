/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OneInThreeSatDefs

namespace MetaMathlibExt.Complexity.NPComplete.OneInThreeSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : OneInThreeSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : OneInThreeSatInstance) :
    oneInThreeSatDec (bitEncode i) = true ↔
      WellFormed i ∧ OneInThreeSatFeasible i := by
  simp [oneInThreeSatDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : OneInThreeSatInstance)
    (h : ¬ WellFormed i) : oneInThreeSatDec (bitEncode i) = false := by
  simp [oneInThreeSatDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : oneInThreeSatDec [true] = false := by
  have h : bitDecode (α := OneInThreeSatInstance) [true] = none := rfl
  simp [oneInThreeSatDec, h]

open Cslib.Logic.LegacyPL

/-- `(x₀, x₁, x₂)` with exactly `x₀` true. -/
example : oneInThreeSatDec (enc (3, [[(0, true), (1, true), (2, true)]])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [true, false, false], rfl, by
    unfold CNFLiteral.Satisfies; decide⟩

/-- Two true literals in a clause violate the exactly-one condition. -/
example : ¬ (∀ clause ∈ ([[(0, true), (1, true), (2, true)]] : CNF), ∃ k < clause.length,
    CNFLiteral.Satisfies (fun x => [true, true, false].getD x false) (clause.getD k (0, false)) ∧
      ∀ j < clause.length,
        CNFLiteral.Satisfies (fun x => [true, true, false].getD x false)
          (clause.getD j (0, false)) → j = k) := by
  unfold CNFLiteral.Satisfies; decide

/-- A clause of two literals is malformed, so the instance is rejected. -/
example : oneInThreeSatDec (enc (2, [[(0, true), (1, true)]])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.OneInThreeSat
