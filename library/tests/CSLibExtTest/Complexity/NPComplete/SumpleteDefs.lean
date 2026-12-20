/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SumpleteDefs

namespace MetaMathlibExt.Complexity.NPComplete.Sumplete

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SumpleteInstance) :
    sumpleteDec (bitEncode i) = true ↔ WellFormed i ∧ SumpleteFeasible i := by
  simp [sumpleteDec, bitDecode_bitEncode]

/-- A pair `(p, q)` reads as the integer `p - q`. -/
example : intOf (0, 3) = -3 ∧ intOf (5, 2) = 3 := ⟨rfl, rfl⟩

/-- The grid `[1, 2]` with row target `2` and column targets `0, 2`: keep only the `2`. -/
example : sumpleteDec (bitEncode (([[(1, 0), (2, 0)]], [(2, 0)], [(0, 0), (2, 0)]) :
    SumpleteInstance)) = true := by
  have hw : WellFormed (([[(1, 0), (2, 0)]], [(2, 0)], [(0, 0), (2, 0)]) : SumpleteInstance) := by
    unfold WellFormed; decide
  have hf : SumpleteFeasible ([[(1, 0), (2, 0)]], [(2, 0)], [(0, 0), (2, 0)]) :=
    ⟨fun _ c => c == 1, by decide, by decide⟩
  simp [sumpleteDec, bitDecode_bitEncode, hw, hf]

/-- The grid `[1]` cannot reach the row target `2`: its row sums to `0` or `1`. -/
private theorem one_two_infeasible : ¬ SumpleteFeasible ([[(1, 0)]], [(2, 0)], [(2, 0)]) := by
  rintro ⟨keep, hr, -⟩
  have h := hr 0 (by decide)
  cases hk : keep 0 0 <;> simp [hk, intOf] at h

/-- The decision problem rejects the well-formed grid `[1]` with targets `2` and `2`. -/
example : WellFormed (([[(1, 0)]], [(2, 0)], [(2, 0)]) : SumpleteInstance) ∧
    sumpleteDec (bitEncode (([[(1, 0)]], [(2, 0)], [(2, 0)]) : SumpleteInstance)) = false :=
  ⟨by unfold WellFormed; decide, by simp [sumpleteDec, bitDecode_bitEncode, one_two_infeasible]⟩

/-- A missing row target reads as `0`, so crossing out everything is feasible; the instance is
malformed, since every row needs a target. -/
example : SumpleteFeasible ([[(1, 0)]], [], [(0, 0)]) ∧
    ¬ WellFormed (([[(1, 0)]], [], [(0, 0)]) : SumpleteInstance) :=
  ⟨⟨fun _ _ => false, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A short row is malformed, although its missing cell reads as `0` and adds nothing. -/
example : SumpleteFeasible ([[]], [(0, 0)], [(0, 0)]) ∧
    ¬ WellFormed (([[]], [(0, 0)], [(0, 0)]) : SumpleteInstance) :=
  ⟨⟨fun _ _ => false, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- Negative entries count: `3` and `-1` kept together reach the row target `2`. -/
example : SumpleteFeasible ([[(3, 0), (0, 1)]], [(2, 0)], [(3, 0), (0, 1)]) :=
  ⟨fun _ _ => true, by decide, by decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : sumpleteDec [true] = false := by
  have h : bitDecode (α := SumpleteInstance) [true] = none := rfl
  simp [sumpleteDec, h]

end MetaMathlibExt.Complexity.NPComplete.Sumplete
