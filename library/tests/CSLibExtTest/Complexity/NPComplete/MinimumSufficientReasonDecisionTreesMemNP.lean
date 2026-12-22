/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTreesMemNP

/-! # Traversal certificates for minimum sufficient reasons -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumSufficientReasonDecisionTreesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTrees

example : minimumSufficientReasonDecisionTreesDec ∈ Cslib.Complexity.NP :=
  minimumSufficientReasonDecisionTrees_mem_NP

private def yesLeaf : List (Bool × ℕ) := [(false, 1)]
private def noLeaf : List (Bool × ℕ) := [(false, 0)]
private def fork := (true, 0) :: (yesLeaf ++ noLeaf)

private def checkTrace (ts : List (Bool × ℕ)) (budget : ℕ) (s : List ℕ)
    (rest : List (Bool × List (Bool × ℕ))) : Bool :=
  let rows := (true, ts) :: rest
  let table := (rows.map fun q => delimit (q.1 :: bitEncode q.2)).flatten
  verify (bitEncode (ts, [true], budget), delimit (bitEncode s) ++ true :: table)

-- Fixing the root makes the false child unreachable, but costs one feature.
example : checkTrace fork 1 [0] [(true, yesLeaf), (false, noLeaf)] = true := by decide +kernel
example : checkTrace fork 0 [0] [(true, yesLeaf), (false, noLeaf)] = false := by decide +kernel

-- An empty reason has to explore both branches. A forged reachability bit cannot hide a leaf.
example : checkTrace fork 0 [] [(true, yesLeaf), (false, noLeaf)] = false := by decide +kernel
example : checkTrace fork 0 [] [(true, yesLeaf), (true, noLeaf)] = false := by decide +kernel
example : checkTrace ((true, 0) :: (yesLeaf ++ yesLeaf)) 0 []
    [(true, yesLeaf), (true, yesLeaf)] = true := by decide +kernel

-- Even in an unreachable subtree the root feature must not be tested a second time.
example : checkTrace ((true, 0) :: (yesLeaf ++ fork)) 1 [0]
    [(true, yesLeaf), (false, fork), (false, yesLeaf), (false, noLeaf)] = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.MinimumSufficientReasonDecisionTreesMemNP
