/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackArcSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : FeedbackArcSetInstance) :
    feedbackArcSetDec (bitEncode i) = true ↔ WellFormed i ∧ FeedbackArcSetFeasible i := by
  simp [feedbackArcSetDec, bitDecode_bitEncode]

/-- The ordering `0, 1` leaves no backward arc in `0 → 1`. -/
example : feedbackArcSetDec (bitEncode ((2, [(0, 1)], 0) : FeedbackArcSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [0, 1], List.Perm.refl _, by decide⟩

/-- Every ordering of the 2-cycle `0 ⇄ 1` puts one of its arcs backward. -/
example :
    WellFormed ((2, [(0, 1), (1, 0)], 0) : FeedbackArcSetInstance) ∧
      feedbackArcSetDec (bitEncode ((2, [(0, 1), (1, 0)], 0) : FeedbackArcSetInstance)) =
        false := by
  have hf : ¬ FeedbackArcSetFeasible ((2, [(0, 1), (1, 0)], 0) : FeedbackArcSetInstance) := by
    rintro ⟨ord, hp, hK⟩
    have h0 : 0 ∈ ord := hp.mem_iff.2 (by simp)
    have h1 : 1 ∈ ord := hp.mem_iff.2 (by simp)
    have hne : ord.idxOf 0 ≠ ord.idxOf 1 := fun h =>
      absurd ((List.idxOf_inj h0).1 h) (by decide)
    have hK' : ((([(0, 1), (1, 0)] : List (ℕ × ℕ)).filter
        fun e => decide (ord.idxOf e.2 < ord.idxOf e.1)).length) ≤ 0 := hK
    simp only [List.filter_cons, List.filter_nil] at hK'
    split_ifs at hK' <;> simp_all
    omega
  exact ⟨by unfold WellFormed; decide, by simp [feedbackArcSetDec, bitDecode_bitEncode, hf]⟩

/-- `DAdj` reads arcs in their direction only. -/
example : DAdj [(0, 1)] 0 1 = true ∧ DAdj [(0, 1)] 1 0 = false := by decide

/-- A loop is malformed. -/
example : feedbackArcSetDec (bitEncode ((1, [(0, 0)], 0) : FeedbackArcSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 0) : FeedbackArcSetInstance) := by
    unfold WellFormed; decide
  simp [feedbackArcSetDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : feedbackArcSetDec [true] = false := by
  have h : bitDecode (α := FeedbackArcSetInstance) [true] = none := rfl
  simp [feedbackArcSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet
