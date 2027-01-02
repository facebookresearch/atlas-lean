/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartialGridRecognitionHardness

/-! # The test for binary trees in the reduction from SAT to PARTIAL GRID GRAPH RECOGNITION -/

namespace CSLibExtTest.Complexity.NPComplete.PartialGridRecognitionHardness

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Path (decodeP_encodeP pathCheck reachMarks)
open MetaMathlibExt.Complexity.NPComplete.PartialGridRecognition

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec partialGridRecognitionDec :=
  satDec_polyManyOneRed_partialGridRecognition

-- The marks after `m` passes, without the encoding, which the kernel does not evaluate.
private theorem pathCheck_pathWord (m : ℕ) (es : List (ℕ × ℕ)) (v : ℕ) :
    pathCheck (pathWord m es v) = (decide (0 < m) && decide (cut m v < m) &&
      (reachMarks m 0 ((es ++ es.map Prod.swap).map fun e =>
        (cut m e.1, cut m e.2))).getD (cut m v) false) := by
  rw [pathWord, pathCheck, decodeP_encodeP]

-- A single vertex and a path whose edges point in different directions.
example : isBinaryTree (1, []) = true ∧ isBinaryTree (3, [(1, 0), (1, 2)]) = true := by
  simp only [isBinaryTree, pathCheck_pathWord]
  decide +kernel

-- A star with three leaves has a vertex on three edges.
example : isBinaryTree (4, [(0, 1), (0, 2), (0, 3)]) = true := by
  simp only [isBinaryTree, pathCheck_pathWord]
  decide +kernel

-- A star with four leaves has a vertex on four edges.
example : isBinaryTree (5, [(0, 1), (0, 2), (3, 0), (0, 4)]) = false := by
  simp only [isBinaryTree, pathCheck_pathWord]
  decide +kernel

-- A triangle has too many edges. With one more vertex the numbers fit, but it is not connected.
example : isBinaryTree (3, [(0, 1), (1, 2), (0, 2)]) = false ∧
    isBinaryTree (4, [(0, 1), (1, 2), (0, 2)]) = false := by
  simp only [isBinaryTree, pathCheck_pathWord]
  decide +kernel

-- There is no tree without vertices.
example : isBinaryTree (0, []) = false := by decide

-- An edge is passed on unchanged. A triangle and an undecodable bit string are not.
example : reduce (bitEncode ((2, [(0, 1)]) : ℕ × List (ℕ × ℕ))) =
    bitEncode ((2, [(0, 1)]) : ℕ × List (ℕ × ℕ)) := by
  have h : isBinaryTree (2, [(0, 1)]) = true := by
    simp only [isBinaryTree, pathCheck_pathWord]
    decide +kernel
  rw [reduce, bitDecode_bitEncode, Option.elim_some, ite_eq_left h]

example : reduce (bitEncode ((3, [(0, 1), (1, 2), (0, 2)]) : ℕ × List (ℕ × ℕ))) =
    bitEncode ((0, [(0, 0)]) : ℕ × List (ℕ × ℕ)) := by
  rw [reduce, bitDecode_bitEncode, Option.elim_some, ite_eq_right (by decide)]

example : reduce [true] = bitEncode ((0, [(0, 0)]) : ℕ × List (ℕ × ℕ)) := by
  rw [reduce, show bitDecode (α := ℕ × List (ℕ × ℕ)) [true] = none from rfl, Option.elim_none]

end CSLibExtTest.Complexity.NPComplete.PartialGridRecognitionHardness
