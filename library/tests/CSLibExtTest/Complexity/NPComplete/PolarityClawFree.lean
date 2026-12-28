/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PolarityClawFree

/-! # Sparse certificates, forbidden configurations and malformed inputs for polarity -/

namespace CSLibExtTest.Complexity.NPComplete.PolarityClawFree

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PolarityClawFree
open MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree
  (PolarityTwoKTwoCFiveFreeInstance Graph)

example : polarityClawFreeDec ∈ Cslib.Complexity.NP := polarityClawFree_mem_NP

-- The empty graph needs neither colors nor vertices in the multipartite part.
example : polarityClawFreeDec (bitEncode ((0, []) : PolarityTwoKTwoCFiveFreeInstance)) = true := by
  simp only [polarityClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact check_sound (cs := []) (A := []) ⟨rfl, by simp [noClaw, ends], by simp [splitOk, ends]⟩

-- One edge, with exponentially many isolated vertices left implicit on the cluster side.
example : polarityClawFreeDec
    (bitEncode ((2 ^ 40, [(1, 0)]) : PolarityTwoKTwoCFiveFreeInstance)) = true := by
  simp only [polarityClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply check_sound (cs := [(1, 0)]) (A := [0, 1])
  exact ⟨by decide, by simp [noClaw, ends, linked], by simp [splitOk, ends, linked]⟩

-- A path of length two cannot lie entirely on the cluster side.
example : ¬ splitOk [(0, 1), (1, 2)] [] := by
  intro h
  have bad := (h 0 (by simp [ends]) 1 (by simp [ends]) 2 (by simp [ends])).2
  simp [linked] at bad

-- An edge and an isolated vertex cannot form a complete multipartite graph. Here the
-- third vertex is isolated within the proposed first part but is still an edge endpoint.
example : ¬ splitOk [(0, 1), (2, 3)] [0, 1, 2] := by
  intro h
  have bad := (h 0 (by simp [ends]) 2 (by simp [ends]) 1 (by simp [ends])).1
  simp [linked] at bad

-- Even a polar graph is rejected if it contains a claw.
example : polarityClawFreeDec
    (bitEncode ((4, [(0, 1), (2, 0), (0, 3)]) : PolarityTwoKTwoCFiveFreeInstance)) = false := by
  simp only [polarityClawFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, h⟩, -⟩
  apply h
  refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

example : polarityClawFreeDec
    (bitEncode ((2, [(0, 1), (1, 0)]) : PolarityTwoKTwoCFiveFreeInstance)) = false := by
  simp [polarityClawFreeDec, WellFormed]

example : polarityClawFreeDec [true] = false := by
  have hd : bitDecode (α := PolarityTwoKTwoCFiveFreeInstance) [true] = none := rfl
  simp [polarityClawFreeDec, hd]

end CSLibExtTest.Complexity.NPComplete.PolarityClawFree
