/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsMemNP

/-!
# Tests for the sparse undirected flow verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.UndirectedFlowWithLowerBoundsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBounds

example : undirectedFlowWithLowerBoundsDec ∈ Cslib.Complexity.NP :=
  undirectedFlowWithLowerBounds_mem_NP

-- A two-edge path in a large vertex set. The first record lists the edge backwards.
private abbrev path : UndirectedFlowWithLowerBoundsInstance :=
  (2 ^ 60, [(1, 0, 1, 3), (1, 2, 2, 4)], 0, 2, 2)

private theorem accepts (C : List (ℕ × ℕ × ℕ)) :
    verify (bitEncode path, bitEncode C) = true ↔ passes path C := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  exact check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)

-- Two entries for the same direction contribute to the same total.
example : verify (bitEncode path, bitEncode ([(0, 1, 1), (0, 1, 1), (1, 2, 2)] : List Transfer)) =
    true := by
  rw [accepts]
  unfold passes WellFormed legal incident balanced
  decide

-- The aggregate exceeds capacity even though each individual transfer fits.
example : verify (bitEncode path, bitEncode ([(0, 1, 2), (0, 1, 2), (1, 2, 4)] : List Transfer)) =
    false := by
  rw [Bool.eq_false_iff, ne_eq, accepts]
  unfold passes WellFormed legal incident balanced
  decide

-- Opposite flows are forbidden even if the net flow would be feasible.
example : verify (bitEncode path, bitEncode ([(0, 1, 3), (1, 0, 1), (1, 2, 2)] : List Transfer)) =
    false := by
  rw [Bool.eq_false_iff, ne_eq, accepts]
  unfold passes WellFormed legal incident balanced
  decide

-- Flow is not conserved at the middle vertex.
example : verify (bitEncode path, bitEncode ([(0, 1, 1), (1, 2, 2)] : List Transfer)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts]
  unfold passes WellFormed legal incident balanced
  decide

-- An incomplete frame does not decode as a certificate.
example : verify (bitEncode path, [true]) = false := by
  simp [verify, show bitDecode (α := List Transfer) [true] = none from rfl]

end CSLibExtTest.Complexity.NPComplete.UndirectedFlowWithLowerBoundsMemNP
