/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognitionMemNP

/-! # Tests of the sparse three-dimensional grid verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition

open MetaMathlibExt.BitstringEncoding
open UnitLengthTreeGridEmbedding (UnitLengthTreeGridEmbeddingInstance)

example : partialThreeDimensionalGridRecognitionDec ∈ Cslib.Complexity.NP :=
  partialThreeDimensionalGridRecognition_mem_NP

private def input (n : ℕ) (es : List (ℕ × ℕ)) : List Bool :=
  bitEncode ((n, es) : UnitLengthTreeGridEmbeddingInstance)

private def vertical (z : ℕ) : List Bool :=
  delimit (record 0 ![0, 0, 0]) ++ delimit (record 1 ![0, 0, z])

-- Only the two endpoints need records, even with many isolated vertices.
example : verify (input 1024 [(0, 1)], vertical 1) = true := by decide
example : verify (input 2 [(0, 1)], vertical 2) = false := by decide
example : verify (input 2 [(0, 1)], []) = false := by decide

-- Distinct labels cannot share a site, even when no edge joins them.
example : verify (input 2 [], vertical 0) = false := by decide
example : verify (input 0 [], []) = true := by decide
example : verify (input 2 [(0, 1), (1, 0)], vertical 1) = false := by decide
example : verify ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition
