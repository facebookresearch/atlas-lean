/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalFormDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : MinimumDisjunctiveNormalFormInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : MinimumDisjunctiveNormalFormInstance) :
    minimumDisjunctiveNormalFormDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumDisjunctiveNormalFormFeasible i := by
  simp [minimumDisjunctiveNormalFormDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : MinimumDisjunctiveNormalFormInstance)
    (h : ¬ WellFormed i) : minimumDisjunctiveNormalFormDec (bitEncode i) = false := by
  simp [minimumDisjunctiveNormalFormDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : minimumDisjunctiveNormalFormDec [true] = false := by
  have h : bitDecode (α := MinimumDisjunctiveNormalFormInstance) [true] = none := rfl
  simp [minimumDisjunctiveNormalFormDec, h]

open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)

/-- The truth table of `x₀` (true exactly on the vector `(1)`) has the one-term DNF `x₀`. -/
example : minimumDisjunctiveNormalFormDec (enc (1, [[true]], 1)) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [[(0, true)]], by decide,
    by decide, fun a ha => ?_⟩
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp ha
  cases b <;> unfold dnfSat <;> decide

/-- A truth-table vector of the wrong length is malformed, so the instance is rejected. -/
example : minimumDisjunctiveNormalFormDec (enc (1, [[true, true]], 1)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm
