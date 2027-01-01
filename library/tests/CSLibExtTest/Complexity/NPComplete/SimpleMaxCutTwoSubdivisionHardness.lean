/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionHardness

/-! # Tests for SAT to SIMPLE MAX CUT on 2-subdivision graphs -/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionHardness

open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivision
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance maxCutDec)
open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec simpleMaxCutTwoSubdivisionDec :=
  satDec_polyManyOneRed_simpleMaxCutTwoSubdivision

-- The 2-subdivision of a triangle is a cycle of nine edges; the bound grows by two per edge.
example : red ((3, [(0, 1), (1, 2), (2, 0)], 2) : MaxCutInstance) =
    ((9, [(0, 3), (3, 4), (4, 1), (1, 5), (5, 6), (6, 2), (2, 7), (7, 8), (8, 0)], 8) :
      MaxCutInstance) := by
  decide

-- A triangle has a cut of two edges, so its 2-subdivision has a cut of eight.
example : simpleMaxCutTwoSubdivisionDec
    (reduce (bitEncode ((3, [(0, 1), (1, 2), (2, 0)], 2) : MaxCutInstance))) = true := by
  rw [← maxCutDec_eq]
  simp only [maxCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold MetaMathlibExt.Complexity.NPComplete.MaxCut.WellFormed; decide, {0}, by simp,
    [(0, 1), (2, 0)], by decide, le_refl _, by simp⟩

-- A triangle has no cut of three edges, so its 2-subdivision has no cut of nine.
example : simpleMaxCutTwoSubdivisionDec
    (reduce (bitEncode ((3, [(0, 1), (1, 2), (2, 0)], 3) : MaxCutInstance))) = false := by
  rw [← maxCutDec_eq]
  simp only [maxCutDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  rintro - ⟨S, -, cut, hsub, hlen, hcross⟩
  have hc : cut = [(0, 1), (1, 2), (2, 0)] := by
    have := hsub.eq_of_length_le (by simpa using hlen)
    exact this
  subst hc
  have h₁ := hcross (0, 1) (by simp)
  have h₂ := hcross (1, 2) (by simp)
  have h₃ := hcross (2, 0) (by simp)
  simp only at h₁ h₂ h₃
  tauto

-- With `K = 0` a well-formed instance is a yes-instance, written as the fixed yes-instance: the
-- 2-subdivision of one edge with `K = 3`.
example : red ((2, [], 0) : MaxCutInstance) =
    ((4, [(0, 2), (2, 3), (3, 1)], 3) : MaxCutInstance) := by
  decide

example : simpleMaxCutTwoSubdivisionDec (bitEncode yesI) = true := by
  simp only [simpleMaxCutTwoSubdivisionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact wellFormed_yesI

-- A malformed instance, here an edge listed with its reverse, is written as the fixed malformed
-- instance, and so is a string that does not decode.
example : red ((2, [(0, 1), (1, 0)], 1) : MaxCutInstance) = noI := by
  decide

example : reduce [true] = bitEncode noI := by
  decide

example : simpleMaxCutTwoSubdivisionDec (bitEncode noI) = false := by
  simp only [simpleMaxCutTwoSubdivisionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => not_wellFormed_noI h.1.1

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionHardness
