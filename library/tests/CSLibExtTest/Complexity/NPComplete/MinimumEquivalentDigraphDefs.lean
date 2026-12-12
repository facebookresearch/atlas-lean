/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumEquivalentDigraphInstance) :
    minimumEquivalentDigraphDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumEquivalentDigraphFeasible i := by
  simp [minimumEquivalentDigraphDec, bitDecode_bitEncode]

/-- `DAdj` reads arcs with their direction. -/
example : DAdj [(0, 1)] 0 1 = true ∧ DAdj [(0, 1)] 1 0 = false := by decide

/-- Keeping the only arc preserves reachability and meets a budget of one. -/
example :
    minimumEquivalentDigraphDec
      (bitEncode ((2, [(0, 1)], 1) : MinimumEquivalentDigraphInstance)) = true := by
  apply (dec_bitEncode _).2
  refine ⟨?_, [(0, 1)], List.Sublist.refl _, by decide, ?_⟩
  · unfold WellFormed
    decide
  · intro u _ v _
    rfl

/-- Deleting the only arc loses the path from `0` to `1`, so the budget `0` fails. -/
example :
    WellFormed ((2, [(0, 1)], 0) : MinimumEquivalentDigraphInstance) ∧
      minimumEquivalentDigraphDec
        (bitEncode ((2, [(0, 1)], 0) : MinimumEquivalentDigraphInstance)) = false := by
  have hf : ¬ MinimumEquivalentDigraphFeasible
      ((2, [(0, 1)], 0) : MinimumEquivalentDigraphInstance) := by
    rintro ⟨F, -, hF, h⟩
    obtain rfl : F = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hF)
    have hE : Reachable 2 [(0, 1)] 0 1 := ⟨[0, 1], by simp, by simp, rfl, rfl, by
      intro j hj
      obtain rfl : j = 0 := by simp at hj; omega
      rfl⟩
    obtain ⟨p, -, hp, h0, h1, hstep⟩ := (h 0 (by decide) 1 (by decide)).1 hE
    match p, hp, h0, h1, hstep with
    | [a], _, h0, h1, _ => simp at h0 h1; omega
    | _ :: _ :: _, _, _, _, hstep => simpa [DAdj] using hstep 0 (by simp)
  exact ⟨by unfold WellFormed; decide,
    by simp [minimumEquivalentDigraphDec, bitDecode_bitEncode, hf]⟩

/-- A loop is malformed, although keeping it preserves reachability within the budget. -/
example :
    MinimumEquivalentDigraphFeasible ((1, [(0, 0)], 1) : MinimumEquivalentDigraphInstance) ∧
      minimumEquivalentDigraphDec
        (bitEncode ((1, [(0, 0)], 1) : MinimumEquivalentDigraphInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 1) : MinimumEquivalentDigraphInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[(0, 0)], List.Sublist.refl _, le_rfl, fun _ _ _ _ => Iff.rfl⟩,
    by simp [minimumEquivalentDigraphDec, bitDecode_bitEncode, hw]⟩

/-- An endpoint out of range, and a repeated arc, are malformed. -/
example : ¬ WellFormed ((2, [(0, 2)], 1) : MinimumEquivalentDigraphInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (0, 1)], 1) : MinimumEquivalentDigraphInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumEquivalentDigraphDec [true] = false := by
  have h : bitDecode (α := MinimumEquivalentDigraphInstance) [true] = none := rfl
  simp [minimumEquivalentDigraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph
