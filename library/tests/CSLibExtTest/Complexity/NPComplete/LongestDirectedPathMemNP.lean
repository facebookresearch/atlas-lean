/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LongestDirectedPathMemNP

/-!
# Tests for the LONGEST DIRECTED PATH verifier

Check the weight threshold on a sparse instance, suffix sums, repeated vertices, duplicate
ordered pairs with different weights and malformed inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.LongestDirectedPathMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath

example : longestDirectedPathDec ∈ Cslib.Complexity.NP := longestDirectedPath_mem_NP

private theorem accepts (i : LongestDirectedPathInstance) (l : List (ℕ × ℕ)) :
    verify (bitEncode i, bitEncode l) = true ↔ WellFormed i ∧ Certifies i l := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    checkInstance_iff (bitDecode_bitEncode i),
    checkPath_iff (bitDecode_bitEncode i) (bitDecode_bitEncode l)]

private abbrev sparse : LongestDirectedPathInstance :=
  (2 ^ 40, [(0, 1, 3), (1, 2, 5), (1, 0, 2)], 8, 0, 2)

-- The two arcs attain the threshold exactly; no enumeration of the vertex set is needed.
example : verify (bitEncode sparse, bitEncode ([(0, 8), (1, 5), (2, 0)] : List (ℕ × ℕ))) = true := by
  rw [accepts]
  constructor
  · unfold WellFormed; decide
  · simp [Certifies, Valid, Links, Link, ends]

-- A truncated certificate cannot pass even on this yes-instance.
example : verify (bitEncode sparse, [true]) = false := by
  have h : bitDecode (α := List (ℕ × ℕ)) [true] = none := rfl
  simp [verify, h]

-- Increasing the first sum without increasing the arc length fails the addition check.
example : verify (bitEncode sparse, bitEncode ([(0, 9), (1, 5), (2, 0)] : List (ℕ × ℕ))) = false := by
  rw [← Bool.not_eq_true, accepts]
  simp [Certifies, Valid, Links, Link, ends, sparse]

-- All sums are correct for this walk, but it revisits 0 and 1.
example : verify (bitEncode sparse,
    bitEncode ([(0, 13), (1, 10), (0, 8), (1, 5), (2, 0)] : List (ℕ × ℕ))) = false := by
  rw [← Bool.not_eq_true, accepts]
  simp [Certifies, Valid]

example (w : List Bool) : verify (bitEncode ((2, [(0, 1, 3), (0, 1, 4)], 3, 0, 1) :
    LongestDirectedPathInstance), w) = false := by
  rw [← Bool.not_eq_true]
  simp [verify, checkInstance_iff (bitDecode_bitEncode _), WellFormed]

example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := LongestDirectedPathInstance) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.LongestDirectedPathMemNP
