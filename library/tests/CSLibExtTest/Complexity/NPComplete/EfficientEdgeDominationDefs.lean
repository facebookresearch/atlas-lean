/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EfficientEdgeDominationDefs

namespace MetaMathlibExt.Complexity.NPComplete.EfficientEdgeDomination

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : EfficientEdgeDominationInstance) :
    efficientEdgeDominationDec (bitEncode i) = true ↔ WellFormed i ∧ EfficientEdgeDominationFeasible i := by
  simp [efficientEdgeDominationDec, bitDecode_bitEncode]

/-- A graph without edges is dominated by no edge at all. -/
example :
    efficientEdgeDominationDec (bitEncode ((1, []) : EfficientEdgeDominationInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, ∅, fun ⟨e, he⟩ => by
    induction e using Sym2.ind with
    | _ a b => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at he⟩

/-- An edge listed in both orientations is malformed. -/
example :
    efficientEdgeDominationDec
        (bitEncode ((2, [(0, 1), (1, 0)]) : EfficientEdgeDominationInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : EfficientEdgeDominationInstance) := by
    unfold WellFormed; decide
  simp [efficientEdgeDominationDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : efficientEdgeDominationDec [true] = false := by
  have h : bitDecode (α := EfficientEdgeDominationInstance) [true] = none := rfl
  simp [efficientEdgeDominationDec, h]

end MetaMathlibExt.Complexity.NPComplete.EfficientEdgeDomination
