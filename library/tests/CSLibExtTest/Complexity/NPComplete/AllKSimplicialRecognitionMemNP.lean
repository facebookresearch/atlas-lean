/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.AllKSimplicialRecognitionMemNP

/-!
# Tests for the sparse neighbourhood verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.AllKSimplicialRecognition

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : allKSimplicialRecognitionDec 3 ∈ Cslib.Complexity.NP :=
  allKSimplicialRecognition_mem_NP 3 le_rfl

-- No record is needed for an isolated vertex, even with a large binary vertex count.
example : verify 3 (bitEncode ((2 ^ 40, []) : AllKSimplicialRecognitionInstance), []) = true := by
  decide

-- The two incidences centred at 1 use opposite fields of their respective records.
example : verify 3 (bitEncode ((3, [(0, 1), (1, 2)]) : AllKSimplicialRecognitionInstance),
    bitEncode ([(0, 1), (0, 0)] : List (ℕ × ℕ))) = true := by
  decide

example : verify 3 (bitEncode ((3, [(0, 1), (1, 2)]) : AllKSimplicialRecognitionInstance),
    bitEncode ([(1, 0), (0, 1)] : List (ℕ × ℕ))) = false := by
  decide

-- A closing edge allows the neighbours to share a label.
example : verify 3 (bitEncode ((3, [(0, 1), (1, 2), (2, 0)]) : AllKSimplicialRecognitionInstance),
    bitEncode ([(0, 0), (0, 0), (0, 0)] : List (ℕ × ℕ))) = true := by
  decide

example : verify 3 (bitEncode ((2, [(0, 1)]) : AllKSimplicialRecognitionInstance),
    bitEncode ([(3, 0)] : List (ℕ × ℕ))) = false := by
  decide

example : verify 3 (bitEncode ((2, [(0, 1), (1, 0)]) : AllKSimplicialRecognitionInstance),
    bitEncode ([(0, 0), (0, 0)] : List (ℕ × ℕ))) = false := by
  decide

-- A short certificate must not hide the last edge from the lockstep scan.
example : verify 3 (bitEncode ((2, [(0, 1)]) : AllKSimplicialRecognitionInstance), []) = false := by
  decide

example : verify 3 ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.AllKSimplicialRecognition
