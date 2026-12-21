/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NonTautology3DnfDefs

namespace MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : NonTautology3DnfInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : NonTautology3DnfInstance) :
    nonTautology3DnfDec (bitEncode i) = true ↔
      WellFormed i ∧ NonTautology3DnfFeasible i := by
  simp [nonTautology3DnfDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : NonTautology3DnfInstance)
    (h : ¬ WellFormed i) : nonTautology3DnfDec (bitEncode i) = false := by
  simp [nonTautology3DnfDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : nonTautology3DnfDec [true] = false := by
  have h : bitDecode (α := NonTautology3DnfInstance) [true] = none := rfl
  simp [nonTautology3DnfDec, h]

open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)

/-- `x₀ ∧ x₀ ∧ x₀` is not a tautology: `x₀ = false` falsifies it. -/
example : nonTautology3DnfDec (enc (1, [[(0, true), (0, true), (0, true)]])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => false, by unfold dnfSat; decide⟩

/-- The empty DNF is excluded, so the instance is rejected. -/
example : nonTautology3DnfDec (enc (1, [])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf
