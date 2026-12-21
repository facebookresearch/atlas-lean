/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognitionMemNP

/-! # Tests for the unit d-track interval graph verifier -/

namespace CSLibExtTest.UnitMultiTrackIntervalRecognition

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognition
open MetaMathlibExt.Complexity.NPComplete.TrackIntervalGraphRecognition
  (TrackIntervalGraphRecognitionInstance)

example (d : ℕ) (hd : 2 ≤ d) : unitMultiTrackIntervalRecognitionDec d ∈ Cslib.Complexity.NP :=
  unitMultiTrackIntervalRecognition_mem_NP d hd

private def graph (es : List (ℕ × ℕ)) : List Bool :=
  bitEncode ((3, es) : TrackIntervalGraphRecognitionInstance)

-- The first track separates the vertices. On the second they touch exactly when k = 0.
private def table (k : ℕ) : List Bool :=
  ([row 0 ![(0, 0), (0, 0)], row 1 ![(2, 0), (1, k)]].map delimit).flatten

-- The third vertex needs no record. Edge orientation has no effect.
example : verify 2 (graph [(1, 0)], table 0) = true := by decide
example : verify 2 (graph [(0, 1)], table 0) = true := by decide
example : verify 2 (graph [(0, 1)], table 1) = false := by decide

-- A second record for vertex 1 cannot conceal a disagreement.
example : verify 2 (graph [(0, 1)], table 0 ++ delimit (row 1 ![(2, 0), (1, 1)])) = false := by
  decide +kernel

-- Reject an invented edge, a missing endpoint and a repeated undirected edge.
example : verify 2 (graph [], table 0) = false := by decide
example : verify 2 (graph [(0, 1)], []) = false := by decide
example : verify 2 (graph [(0, 1), (1, 0)], table 0) = false := by decide

-- An empty table suffices only for an edgeless graph, not a broken input frame.
example : verify 2 (graph [], []) = true := by decide
example : verify 2 ([true], []) = false := by decide

end CSLibExtTest.UnitMultiTrackIntervalRecognition
