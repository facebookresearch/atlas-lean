/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TatamibariMemNP

/-!
# TATAMIBARI verifier tests

Exercise the frame checks, the compressed coverage test and the four-corner rule.
-/

namespace CSLibExtTest.Complexity.NPComplete.TatamibariMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.Tatamibari

example : tatamibariDec ∈ Cslib.Complexity.NP := tatamibari_mem_NP

private def board (n : ℕ) : TatamibariInstance := (2, n, [(0, 0, 0), (1, 2, 2)])
private def partition : List Entry := [(0, 0, 0, 2, 2), (1, 0, 2, 2, 1)]

-- A square beside a vertical domino. Adding one column leaves a strip uncovered.
example : verify (bitEncode (board 3), bitEncode partition) = true := by decide +kernel
example : verify (bitEncode (board 4), bitEncode partition) = false := by decide +kernel

-- A horizontal clue in a square and an incomplete input frame are both rejected.
example : verify (bitEncode ((1, 1, [(0, 0, 1)]) : TatamibariInstance),
    bitEncode ([(0, 0, 0, 1, 1)] : List Entry)) = false := by decide
example : verify ([true], bitEncode partition) = false := by decide

-- Two occurrences of one clue cannot be certified by one rectangle, or by overlapping ones.
private def repeated := bitEncode ((1, 1, [(0, 0, 0), (0, 0, 0)]) : TatamibariInstance)
example : verify (repeated, bitEncode ([(0, 0, 0, 1, 1)] : List Entry)) = false := by decide
example : verify (repeated, bitEncode ([(0, 0, 0, 1, 1), (1, 0, 0, 1, 1)] : List Entry)) =
    false := by decide +kernel

-- Four singletons meet at (1,1); counting one of them twice is not a violation.
example : safe (0, 0, 0, 1, 1) (1, 0, 1, 1, 1) (2, 1, 0, 1, 1) (3, 1, 1, 1, 1) = false := by
  decide
example : safe (0, 0, 0, 1, 1) (1, 0, 1, 1, 1) (2, 1, 0, 1, 1) (2, 1, 0, 1, 1) = true := by
  decide

end CSLibExtTest.Complexity.NPComplete.TatamibariMemNP
