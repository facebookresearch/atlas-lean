/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Minimum3DnfSatisfiabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.Minimum3DnfSatisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : Minimum3DnfSatisfiabilityInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : Minimum3DnfSatisfiabilityInstance) :
    minimum3DnfSatisfiabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ Minimum3DnfSatisfiabilityFeasible i := by
  simp [minimum3DnfSatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : Minimum3DnfSatisfiabilityInstance)
    (h : ¬ WellFormed i) : minimum3DnfSatisfiabilityDec (bitEncode i) = false := by
  simp [minimum3DnfSatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : minimum3DnfSatisfiabilityDec [true] = false := by
  have h : bitDecode (α := Minimum3DnfSatisfiabilityInstance) [true] = none := rfl
  simp [minimum3DnfSatisfiabilityDec, h]

/-- A conjunctive clause counts when all its literals hold; repeated clauses count again. -/
example : satisfiedCount (fun _ => true) [[(0, true)], [(0, true)], [(0, true), (1, false)]] =
    2 := by decide

/-- `x₀` and `¬x₀`: every assignment satisfies exactly one clause, within `K = 1`. -/
example : minimum3DnfSatisfiabilityDec (enc (1, [[(0, true)], [(0, false)]], 1)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => true, by decide⟩

/-- A bound `K = 0` is malformed, so the instance is rejected. -/
example : minimum3DnfSatisfiabilityDec (enc (1, [[(0, true)]], 0)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.Minimum3DnfSatisfiability
