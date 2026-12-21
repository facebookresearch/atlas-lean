/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLatenessTwoProcessorFixedAllocationMaxLatenessMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for two-processor maximum lateness
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLateness

open MetaMathlibExt.BitstringEncoding

private def parallel : TwoProcessorFixedAllocationMaxLatenessInstance :=
  ([(2, [0], 3), (2, [1], 3), (1, [0, 1], 4)], 0, 1)

private def conflict : TwoProcessorFixedAllocationMaxLatenessInstance :=
  ([(2, [0], 2), (2, [0], 2)], 0, 0)

private theorem accepted : twoProcessorFixedAllocationMaxLatenessDec (bitEncode parallel) := by
  classical
  simp only [twoProcessorFixedAllocationMaxLatenessDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, parallel], fun j => if j.val = 2 then 2 else 0, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [parallel]
  · intro i
    fin_cases i <;> simp [parallel]

private theorem rejected : ¬twoProcessorFixedAllocationMaxLatenessDec (bitEncode conflict) := by
  classical
  simp only [twoProcessorFixedAllocationMaxLatenessDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨-, s, hs, hd⟩
  let i : Fin conflict.1.length := ⟨0, by decide⟩
  let j : Fin conflict.1.length := ⟨1, by decide⟩
  have h : s i + 2 ≤ s j ∨ s j + 2 ≤ s i :=
    hs i j (by decide +revert) ⟨0, by decide +revert, by decide +revert⟩
  have hi : s i + 2 + 0 ≤ 2 + 0 := hd i
  have hj : s j + 2 + 0 ≤ 2 + 0 := hd j
  omega

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode parallel).length ∧
      R (bitEncode parallel, w)) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode conflict).length →
      ¬R (bitEncode conflict, w) := by
  obtain ⟨p, R, hR, h⟩ := twoProcessorFixedAllocationMaxLateness_mem_NP
  exact ⟨p, R, hR, (h _).mp accepted,
    fun w hw hyes => rejected ((h _).mpr ⟨w, hw, hyes⟩)⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLateness
