/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FloodItMemNP

/-!
# Tests for the FLOOD-IT verifier

The bottom right tile in this example needs a parent in its own layer. A depth tie would
leave it with no earlier neighbour. The binary time can be much larger than the board.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FloodIt

open BitstringEncoding

private def sample (t d : ℕ) : List Entry :=
  [(0, 0, 0, 0, 0), (0, 1, 1, t, 1), (1, 0, 1, t, 1), (1, 1, 1, t, d)]

example : verify 3 (bitEncode ((2, [0, 1, 1, 1], 2^100) : FloodItInstance),
    bitEncode (sample (2^100) 2)) = true := by
  apply (verify_iff 3 (bitDecode_bitEncode _) (bitDecode_bitEncode _)).mpr
  refine ⟨by decide, rfl, ?_, List.all_eq_true.mp (by decide)⟩
  simp only [sample, List.cons_append, List.nil_append]
  exact .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil))))

-- No parent at a smaller depth, and no direct edge from the origin.
example : localCheck 2 3 1 (sample 1 1) (1, 1, 1, 1, 1) = false := by decide

-- Two different colors cannot enter the flooded region simultaneously.
example : localCheck 2 3 1 (sample 0 2) (0, 0, 0, 0, 0) = false := by decide

-- A time above the move limit and a premature row break both fail.
example : localCheck 2 3 0 (sample 1 2) (0, 1, 1, 1, 1) = false := by decide
example : follows 2 (0, 0, 0, 0, 0) (1, 0, 1, 1, 1) = false := by decide

example : floodItDec 3 ∈ Cslib.Complexity.NP := floodIt_mem_NP 3 le_rfl

end MetaMathlibExt.Complexity.NPComplete.FloodIt
