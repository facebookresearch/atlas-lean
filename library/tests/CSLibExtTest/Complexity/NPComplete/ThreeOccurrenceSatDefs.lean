/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeOccurrenceSatDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeOccurrenceSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Logic.LegacyPL

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : ThreeOccurrenceSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : ThreeOccurrenceSatInstance) :
    threeOccurrenceSatDec (bitEncode i) = true ↔
      WellFormed i ∧ ThreeOccurrenceSatFeasible i := by
  simp [threeOccurrenceSatDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : ThreeOccurrenceSatInstance)
    (h : ¬ WellFormed i) : threeOccurrenceSatDec (bitEncode i) = false := by
  simp [threeOccurrenceSatDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : threeOccurrenceSatDec [true] = false := by
  have h : bitDecode (α := ThreeOccurrenceSatInstance) [true] = none := rfl
  simp [threeOccurrenceSatDec, h]

/-- The clause `(x₀)` is satisfied by `x₀ = true`. -/
example : threeOccurrenceSatDec (enc (1, [[(0, true)]])) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [true], rfl, ?_⟩
  unfold CNF.Satisfies CNFClause.Satisfies CNFLiteral.Satisfies
  decide

/-- The bound counts clauses, not occurrences: `x₀` three times in one clause counts once. -/
example : WellFormed (1, [[(0, true), (0, false), (0, true)], [(0, true)], [(0, false)]]) := by
  unfold WellFormed; decide

/-- A variable in four clauses is malformed, so the instance is rejected. -/
example : threeOccurrenceSatDec (enc (1, [[(0, true)], [(0, true)], [(0, true)], [(0, true)]])) =
    false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.ThreeOccurrenceSat
