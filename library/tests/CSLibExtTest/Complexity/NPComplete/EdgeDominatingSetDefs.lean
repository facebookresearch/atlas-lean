/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EdgeDominatingSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : EdgeDominatingSetInstance) :
    edgeDominatingSetDec (bitEncode i) = true ↔ WellFormed i ∧ EdgeDominatingSetFeasible i := by
  simp [edgeDominatingSetDec, bitDecode_bitEncode]

/-- The single edge dominates itself. -/
example :
    edgeDominatingSetDec (bitEncode ((2, [(0, 1)], 1) : EdgeDominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [(0, 1)], List.Sublist.refl _, by simp,
    by simp⟩

/-- An edge needs a dominating edge, so the bound `0` fails. -/
example :
    WellFormed ((2, [(0, 1)], 0) : EdgeDominatingSetInstance) ∧
      edgeDominatingSetDec (bitEncode ((2, [(0, 1)], 0) : EdgeDominatingSetInstance)) =
        false := by
  have hf : ¬ EdgeDominatingSetFeasible ((2, [(0, 1)], 0) : EdgeDominatingSetInstance) := by
    rintro ⟨D, -, hlen, h⟩
    obtain rfl : D = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    simpa using h (0, 1) (by simp)
  exact ⟨by unfold WellFormed; decide, by simp [edgeDominatingSetDec, bitDecode_bitEncode, hf]⟩

/-- `Adj` reads an edge in both directions. -/
example : Adj [(0, 1)] 1 0 = true ∧ Adj [(0, 1)] 0 2 = false := by decide

/-- An edge listed in both orientations is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : EdgeDominatingSetInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : edgeDominatingSetDec [true] = false := by
  have h : bitDecode (α := EdgeDominatingSetInstance) [true] = none := rfl
  simp [edgeDominatingSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet
