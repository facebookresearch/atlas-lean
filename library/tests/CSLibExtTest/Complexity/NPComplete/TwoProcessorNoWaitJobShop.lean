/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop

/-! # No-wait job-shop schedules with zero-length tasks -/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorNoWaitJobShop

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling (JobShopSchedulingInstance)

-- Both tasks start at zero on different processors, and the second finishes at the deadline.
private abbrev simultaneous : JobShopSchedulingInstance := (2, [[(0, 1), (1, 2)]], 1)

private theorem accepted : twoProcessorNoWaitJobShopDec (bitEncode simultaneous) = true := by
  simp only [twoProcessorNoWaitJobShopDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, fun _ => 0, by decide, by decide, by decide, by decide, by decide⟩
  unfold WellFormed MetaMathlibExt.Complexity.NPComplete.JobShopScheduling.WellFormed
  decide

-- Revisiting the first processor after two zero-length tasks forces a forbidden tie.
private abbrev revisit : JobShopSchedulingInstance := (2, [[(0, 1), (0, 2), (1, 1)]], 1)

private theorem rejected : twoProcessorNoWaitJobShopDec (bitEncode revisit) = false := by
  simp only [twoProcessorNoWaitJobShopDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, hi, -, -, -, hn⟩
  have h₁ := hn ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have h₂ := hn ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ rfl
  exact absurd (hi ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (h₂.trans h₁)) (by decide)

-- The same polynomial-time verifier handles both instances and a truncated frame.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode simultaneous).length ∧
      R (bitEncode simultaneous, w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode revisit).length →
      R (bitEncode revisit, w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hR, h⟩ := twoProcessorNoWaitJobShop_mem_NP
  refine ⟨p, R, hR, (h _).mp accepted, ?_, ?_⟩
  · intro w hw
    exact Bool.eq_false_iff.mpr fun e => Bool.false_ne_true (rejected.symm.trans
      ((h _).mpr ⟨w, hw, e⟩))
  · intro w hw
    have bad : twoProcessorNoWaitJobShopDec [true] = false := rfl
    exact Bool.eq_false_iff.mpr fun e => Bool.false_ne_true (bad.symm.trans
      ((h _).mpr ⟨w, hw, e⟩))

end CSLibExtTest.Complexity.NPComplete.TwoProcessorNoWaitJobShop
