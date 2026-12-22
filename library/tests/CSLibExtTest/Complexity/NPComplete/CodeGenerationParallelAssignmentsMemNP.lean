/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsMemNP

/-!
# CODE GENERATION FOR PARALLEL ASSIGNMENTS belongs to NP: tests

The theorem in the form stated for the problem; the check on the swap `v₀ ← op(v₁)`,
`v₁ ← op(v₀)` with bound `1`, for the certificate of the identity order and for certificates that
leave out a weight, repeat a position or exceed the bound; the raw check on encodings; and an
operand set that writes one variable in two ways, which decode to the same number and which the
distinctness check counts together.
-/

namespace CSLibExtTest.Complexity.NPComplete.CodeGenerationParallelAssignmentsMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignments

-- The theorem, in the form stated for the problem.
example : codeGenerationParallelAssignmentsDec ∈ Cslib.Complexity.NP :=
  codeGenerationParallelAssignments_mem_NP

-- The swap with bound `1`, the instance `swap 1` of the tests of
-- `CSLibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsDefs`.
private abbrev swap : CodeGenerationParallelAssignmentsInstance := (2, [[1], [0]], 1)

-- In the identity order, `v₀` runs first and `v₁ ← op(v₀)` reads it later: `v₀` has weight `1`,
-- `v₁` weight `0`, and the slack is `0`.
example : check swap ([0, 1], [1, 0], 0) = true := by decide

-- The same order with the weight on `v₁` instead fails: `v₀` is read after it is overwritten.
example : check swap ([0, 1], [0, 1], 0) = false := by decide

-- Two variables at the same position do not describe an order.
example : check swap ([0, 0], [1, 0], 0) = false := by decide

-- The weights and the slack must sum to the bound.
example : check swap ([0, 1], [1, 0], 1) = false := by decide

-- On encodings, the raw check is the check.
example : checkRaw (bitEncode swap) (bitEncode (([0, 1], [1, 0], 0) : List ℕ × List ℕ × ℕ)) =
    true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- The variable `2` written as `[false, true]`, its canonical code, and as `[false]`; both decode
-- to `2`.
example : decodeNat [false] = 2 ∧ encodeNat 2 = [false, true] := by decide

-- The operand set `[2, 2]` written in those two ways is caught by the distinctness check, which
-- compares the normalized codes, although its raw frames are distinct.
example : operandsOkRaw (encodeNat 3) (delimit [false, true] ++ delimit [false]) = false ∧
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
      (delimit [false, true] ++ delimit [false]) [true, true] = true := by
  decide

end CSLibExtTest.Complexity.NPComplete.CodeGenerationParallelAssignmentsMemNP
