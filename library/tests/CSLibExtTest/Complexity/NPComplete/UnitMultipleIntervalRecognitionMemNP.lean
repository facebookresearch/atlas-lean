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

example (d : ℕ) : unitMultipleIntervalRecognitionDec d ∈ Cslib.Complexity.NP :=
  unitMultipleIntervalRecognition_mem_NP d

-- A single edge with isolated vertices. The two closed intervals meet only at one endpoint.
private abbrev sparse : UnitMultipleIntervalRecognitionInstance := (1000, [(0, 1)])
private abbrev touching : Cert := (2, [((0, 0), 0, 2), ((1, 1), 2, 4)])

example : verify 2 (sparse, touching) = true := by decide

-- The identical contact is forbidden between slots of one vertex or on a non-edge.
example : ¬ Valid 2 [] 2 [((0, 0), 0, 2), ((0, 1), 2, 4)] := by
  simp [Valid, Meet, Linked]

example : ¬ Valid 2 [] 2 touching.2 := by
  simp [Valid, Meet, Linked]

-- Reusing a slot for two different, even disjoint, intervals is forbidden.
example : ¬ Valid 2 [] 2 [((0, 0), 0, 2), ((0, 0), 3, 5)] := by
  simp [Valid, Meet, Linked]

-- The shared verifier rejects a malformed certificate when decoding the pair fails.
example : (bitDecode (delimit (bitEncode sparse) ++ [true])).elim false (verify 2) = false := by
  rfl

end CSLibExtTest.Complexity.NPComplete.UnitMultipleIntervalRecognitionMemNP
