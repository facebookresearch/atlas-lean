/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognitionMemNP

/-! # Unit 2-interval graph recognition tests -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open UnitTwoIntervalGraphRecognition
open IntervalNumberAtMostK (IntervalNumberAtMostKInstance)

example : unitTwoIntervalGraphRecognitionDec ∈ Cslib.Complexity.NP :=
  unitTwoIntervalGraphRecognition_mem_NP

example : unitTwoIntervalGraphRecognitionDec [] = false := rfl

-- The empty graph needs no endpoints.
example : unitTwoIntervalGraphRecognitionDec
    (bitEncode ((0, []) : IntervalNumberAtMostKInstance)) = true := by
  simp only [unitTwoIntervalGraphRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by simp, by simp⟩, Fin.elim0, fun v => Fin.elim0 v, fun u => Fin.elim0 u⟩

-- A loop is invalid at every vertex count, including zero and one.
example (n : ℕ) : unitTwoIntervalGraphRecognitionDec
    (bitEncode ((n, [(0, 0)]) : IntervalNumberAtMostKInstance)) = false := by
  simp [unitTwoIntervalGraphRecognitionDec, IntervalNumberAtMostK.WellFormed]
