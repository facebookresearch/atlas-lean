/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionMemNP

/-!
# Tests for internal macro data compression with the pointer cost in the input
-/

namespace CSLibExtTest.Complexity.NPComplete.InternalMacroDataCompression

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression
open MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompression

-- With unit pointer cost a pointer to the final two letters saves one symbol.
example : internalMacroDataCompressionDec (bitEncode (2, [1, 0, 1, 0], 1, 3)) = true := by
  classical
  rw [internalMacroDataCompressionDec, bitDecode_bitEncode]
  let w : List MacroSymbol := [.inl 1, .inl 0]
  refine decide_eq_true ⟨by simp [WellFormed], .inr 0 :: w, ?_, by decide,
    fun _ => w, fun _ _ => ⟨[.inr 0], [], rfl⟩, .single ⟨[], w, 0, rfl, rfl⟩⟩
  simp [IsOver, w]

-- Even a cost larger than the budget does not prevent a literal representation.
example (h : ℕ) (hh : 0 < h) :
    internalMacroDataCompressionDec (bitEncode (1, [0, 0], h, 2)) = true := by
  classical
  simp only [internalMacroDataCompressionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed, hh], [.inl 0, .inl 0], by simp [IsOver],
    by simp [pointerCount], fun _ => [], by simp, .refl⟩

example : internalMacroDataCompressionDec (bitEncode (0, ([] : List ℕ), 1, 1)) = true := by
  classical
  simp only [internalMacroDataCompressionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], [], by simp [IsOver], by decide, fun _ => [], by simp, .refl⟩

example : internalMacroDataCompressionDec (bitEncode (1, [0], 0, 1)) = false := by
  classical
  simp [internalMacroDataCompressionDec, WellFormed]

example : internalMacroDataCompressionDec (bitEncode (0, ([] : List ℕ), 1, 0)) = false := by
  classical
  simp [internalMacroDataCompressionDec, WellFormed]

example : internalMacroDataCompressionDec (bitEncode (1, [1], 1, 1)) = false := by
  classical
  simp [internalMacroDataCompressionDec, WellFormed]

example : internalMacroDataCompressionDec [] = false := rfl

example : internalMacroDataCompressionDec ∈ Cslib.Complexity.NP :=
  internalMacroDataCompression_mem_NP

end CSLibExtTest.Complexity.NPComplete.InternalMacroDataCompression
