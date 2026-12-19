/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPegDefs

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : MastermindSatisfiabilityBlackPegInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : MastermindSatisfiabilityBlackPegInstance) :
    mastermindSatisfiabilityBlackPegDec (bitEncode i) = true ↔
      WellFormed i ∧ MastermindSatisfiabilityBlackPegFeasible i := by
  simp [mastermindSatisfiabilityBlackPegDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : MastermindSatisfiabilityBlackPegInstance)
    (h : ¬ WellFormed i) : mastermindSatisfiabilityBlackPegDec (bitEncode i) = false := by
  simp [mastermindSatisfiabilityBlackPegDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : mastermindSatisfiabilityBlackPegDec [true] = false := by
  have h : bitDecode (α := MastermindSatisfiabilityBlackPegInstance) [true] = none := rfl
  simp [mastermindSatisfiabilityBlackPegDec, h]

open MastermindSatisfiability (blackPegs)

/-- The guess `(0)` with one black peg is matched by the code `(0)`. -/
example : mastermindSatisfiabilityBlackPegDec (enc (2, 1, [([0], 1)])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => 0, by
    unfold blackPegs; decide⟩

/-- A guess of the wrong length is malformed, so the instance is rejected. -/
example : mastermindSatisfiabilityBlackPegDec (enc (2, 1, [([0, 0], 1)])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg
