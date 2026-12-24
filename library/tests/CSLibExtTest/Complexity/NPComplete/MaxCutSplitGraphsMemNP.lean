/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MaxCutSplitGraphsMemNP

/-!
# Tests for MAX CUT on split graphs

Exercise the split check independently of the cut witness, then check the framing and
bounds at the interface to the cut verifier.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxCutSplitGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxCutSplitGraphs

example : maxCutSplitGraphsDec ∈ Cslib.Complexity.NP := maxCutSplitGraphs_mem_NP

-- The edge between the two clique vertices is listed in reverse order. Isolates need no row.
private def path (k : ℕ) : MaxCutSplitGraphsInstance := (1000, [(1, 0), (1, 2), (3, 2)], k)

private def cert (C : List ℕ) (w : List Bool := []) := delimit (bitEncode C) ++ w

example : twoParts (bitEncode (path 2)) =
    bitEncode ((1000, [(1, 0), (1, 2), (3, 2)], 2, 2) : ℕ × List (ℕ × ℕ) × ℕ × ℕ) := by
  decide +kernel

-- A test verifier accepting the empty cut witness isolates the extra checks made here.
private def extra (x w : List Bool) := verify 0 (fun _ => true) (x, w)

example : extra (bitEncode (path 2)) (cert [2, 1]) = true := by decide +kernel

-- A clique missing an edge, and a vertex cover which is not a clique.
example : extra (bitEncode (path 2)) (cert [1]) = false := by decide +kernel

example : extra (bitEncode (path 2)) (cert [0, 2]) = false := by decide +kernel

example : extra (bitEncode (path 0)) (cert [1, 2]) = false := by decide +kernel

-- Malformed instance and malformed clique list.
example : extra [true] (cert [1, 2]) = false := by decide +kernel

example : extra (bitEncode (path 2)) (delimit [true]) = false := by decide +kernel

-- A longer suffix cannot use the space budget for the split list.
example : extra (bitEncode (path 2)) (cert [1, 2] [true]) = false := by decide +kernel

example : verify 0 (fun _ => false) (bitEncode (path 2), cert [1, 2]) = false := by
  simp [verify]

end CSLibExtTest.Complexity.NPComplete.MaxCutSplitGraphsMemNP
