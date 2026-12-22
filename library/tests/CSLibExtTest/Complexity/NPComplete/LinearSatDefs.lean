/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LinearSatDefs

namespace MetaMathlibExt.Complexity.NPComplete.LinearSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : LinearSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : LinearSatInstance) :
    linearSatDec (bitEncode i) = true ↔
      WellFormed i ∧ LinearSatFeasible i := by
  simp [linearSatDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : LinearSatInstance)
    (h : ¬ WellFormed i) : linearSatDec (bitEncode i) = false := by
  simp [linearSatDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : linearSatDec [true] = false := by
  have h : bitDecode (α := LinearSatInstance) [true] = none := rfl
  simp [linearSatDec, h]

open Cslib.Logic.LegacyPL

/-- The one clause `(x₀)` is satisfied by `x₀ = true`. -/
example : linearSatDec (enc (1, [[(0, true)]])) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed vars; decide, [true], rfl, ?_⟩
  unfold CNF.Satisfies CNFClause.Satisfies CNFLiteral.Satisfies
  decide

/-- Two clauses sharing two variables are not linear. -/
example : ¬ WellFormed (2, [[(0, true), (1, true)], [(0, false), (1, false)]]) := by
  unfold WellFormed vars; decide

/-- Variables must increase strictly within a clause, so this instance is rejected. -/
example : linearSatDec (enc (2, [[(1, true), (0, true)]])) = false :=
  rejects_malformed _ (by unfold WellFormed vars; decide)

end MetaMathlibExt.Complexity.NPComplete.LinearSat
