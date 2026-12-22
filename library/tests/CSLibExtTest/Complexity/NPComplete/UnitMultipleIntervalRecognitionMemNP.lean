/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionMemNP

/-! # Sparse certificates for unit multiple interval recognition -/

namespace CSLibExtTest.Complexity.NPComplete.UnitMultipleIntervalRecognitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open UnitMultipleIntervalRecognition

example (d : ℕ) (hd : 2 ≤ d) : unitMultipleIntervalRecognitionDec d ∈ Cslib.Complexity.NP :=
  unitMultipleIntervalRecognition_mem_NP d hd

-- A single edge with isolated vertices. The two closed intervals meet only at one endpoint.
private abbrev sparse : UnitMultipleIntervalRecognitionInstance := (1000, [(0, 1)])
private abbrev touching : Cert := (2, [((0, 0), 0, 2), ((1, 1), 2, 4)])

example : verify 2 (bitEncode sparse, bitEncode touching) = true := by
  rw [verify_iff 2 (bitDecode_bitEncode sparse) (bitDecode_bitEncode touching)]
  simp [WellFormed, BalancedTwoIntervalGraphRecognition.WellFormed, Valid, Meet, Linked]

-- The identical contact is forbidden between slots of one vertex or on a non-edge.
example : ¬ Valid 2 [] 2 [((0, 0), 0, 2), ((0, 1), 2, 4)] := by
  simp [Valid, Meet, Linked]

example : ¬ Valid 2 [] 2 touching.2 := by
  simp [Valid, Meet, Linked]

-- Reusing a slot for two different, even disjoint, intervals is forbidden.
example : ¬ Valid 2 [] 2 [((0, 0), 0, 2), ((0, 0), 3, 5)] := by
  simp [Valid, Meet, Linked]

example : verify 2 (bitEncode sparse, [true]) = false := by
  have bad : bitDecode (α := Cert) [true] = none := rfl
  simp [verify, bad]

end CSLibExtTest.Complexity.NPComplete.UnitMultipleIntervalRecognitionMemNP
