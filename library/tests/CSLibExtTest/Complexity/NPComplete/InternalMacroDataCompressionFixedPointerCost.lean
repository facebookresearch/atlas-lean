/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost

/-!
# Fixed-cost internal macro compression tests

A pointer copies three literals at cost two. The empty word is allowed, but the bound
must be positive and every letter must belong to the alphabet.
-/

namespace CSLibExtTest.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression
open MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost

example : internalMacroDataCompressionFixedPointerCostDec 2
    (bitEncode (2, [0, 1, 0, 0, 1, 0], 5)) = true := by
  classical
  simp only [internalMacroDataCompressionFixedPointerCostDec, bitDecode_bitEncode, decide_eq_true_eq]
  let d : List MacroSymbol := [.inl 0, .inl 1, .inl 0]
  refine ⟨by simp [WellFormed], d ++ [.inr 0], ?_, ?_, fun _ => d,
    fun _ _ => ⟨[], [.inr 0], rfl⟩, .single ⟨d, [], 0, rfl, rfl⟩⟩
  · simp [IsOver, d]
  · decide

example (h : ℕ) (hh : 2 ≤ h) : internalMacroDataCompressionFixedPointerCostDec h
    (bitEncode (0, ([] : List ℕ), 1)) = true := by
  classical
  simp only [internalMacroDataCompressionFixedPointerCostDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by simp, by change 0 < h; omega, Nat.zero_lt_one⟩, [], by simp [IsOver],
    by simp [pointerCount], fun _ => [], fun _ _ => ⟨[], [], rfl⟩, .refl⟩

example : internalMacroDataCompressionFixedPointerCostDec 2
    (bitEncode (2, [2], 5)) = false := by
  classical
  simp [internalMacroDataCompressionFixedPointerCostDec, WellFormed, withCost]

example : internalMacroDataCompressionFixedPointerCostDec 2
    (bitEncode (0, ([] : List ℕ), 0)) = false := by
  classical
  simp [internalMacroDataCompressionFixedPointerCostDec, WellFormed, withCost]

example : internalMacroDataCompressionFixedPointerCostDec 2 [] = false := rfl

example : internalMacroDataCompressionFixedPointerCostDec 2 ∈ Cslib.Complexity.NP :=
  internalMacroDataCompressionFixedPointerCost_mem_NP 2 le_rfl

end CSLibExtTest.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
