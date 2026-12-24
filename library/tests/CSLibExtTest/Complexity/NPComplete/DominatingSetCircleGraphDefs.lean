/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraphDefs

/-! Crossing, nesting, and malformed inputs for circle-graph domination. -/

open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph
open MetaMathlibExt.BitstringEncoding

example : (circleGraph [(0, 2), (1, 3)]).Adj 0 1 :=
  (SimpleGraph.fromRel_adj _ _ _).mpr (by decide)

example : ¬ (circleGraph [(0, 3), (1, 2)]).Adj 0 1 := by
  rw [circleGraph, SimpleGraph.fromRel_adj]
  decide

example : dominatingSetCircleGraphDec [] = false := rfl

example : dominatingSetCircleGraphDec
    (bitEncode (([(0, 1), (1, 2)], 2) : DominatingSetCircleGraphInstance)) = false := by
  simp [dominatingSetCircleGraphDec, WellFormed]
