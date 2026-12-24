/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.UniformSparsestCutMemNP

/-!
# UNIFORM SPARSEST CUT verifier tests
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut

open BitstringEncoding

example : uniformSparsestCutDec ∈ Cslib.Complexity.NP := uniformSparsestCut_mem_NP

-- Exactly at the threshold, with a repeated vertex in the certificate.
example : verify (bitEncode ((3, [(0, 1)], 1, 2) : UniformSparsestCutInstance))
    (bitEncode ([0, 0] : List ℕ)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [WellFormed, validCut, cutSize]

-- The same crossing edge now exceeds the threshold.
example : verify (bitEncode ((3, [(0, 1)], 1, 3) : UniformSparsestCutInstance))
    (bitEncode ([0] : List ℕ)) ≠ true := by
  rw [Ne, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [validCut, cutSize]

-- A singleton isolated vertex works even for a large binary vertex bound.
example : verify (bitEncode ((2 ^ 80, [], 1, 7) : UniformSparsestCutInstance))
    (bitEncode ([1] : List ℕ)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [WellFormed, validCut, cutSize]

-- Duplicating an edge, in either orientation, invalidates the input.
example : verify (bitEncode ((3, [(0, 1), (0, 1)], 1, 1) : UniformSparsestCutInstance))
    (bitEncode ([2] : List ℕ)) ≠ true := by
  rw [Ne, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [WellFormed]

example : verify (bitEncode ((3, [(0, 1), (1, 0)], 1, 1) : UniformSparsestCutInstance))
    (bitEncode ([2] : List ℕ)) ≠ true := by
  rw [Ne, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [WellFormed]

example : verify [] [] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut
