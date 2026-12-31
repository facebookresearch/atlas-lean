/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTreesMemNP

/-! # Certificates for minimum sufficient reasons -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumSufficientReasonDecisionTreesMemNP

open MetaMathlibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTrees

example : minimumSufficientReasonDecisionTreesDec ∈ Cslib.Complexity.NP :=
  minimumSufficientReasonDecisionTrees_mem_NP

private def yesLeaf : List (Bool × ℕ) := [(false, 1)]
private def noLeaf : List (Bool × ℕ) := [(false, 0)]
private def fork := (true, 0) :: (yesLeaf ++ noLeaf)

-- Fixing the root makes the false child unreachable, but costs one feature.
example : verify ((fork, [true], 1), [0]) = true := by decide +kernel
example : verify ((fork, [true], 0), [0]) = false := by decide +kernel

-- An empty reason has to explore both branches.
example : verify ((fork, [true], 0), []) = false := by decide +kernel
example : verify (((true, 0) :: (yesLeaf ++ yesLeaf), [true], 0), []) = true := by decide +kernel

-- Even in an unreachable subtree the root feature must not be tested a second time.
example : verify (((true, 0) :: (yesLeaf ++ fork), [true], 1), [0]) = false := by decide +kernel

-- The tokens must form exactly one tree over the features of the instance.
example : verify ((yesLeaf ++ yesLeaf, [true], 0), []) = false := by decide +kernel
example : verify (((true, 0) :: yesLeaf, [true], 1), [0]) = false := by decide +kernel
example : verify (((true, 1) :: (yesLeaf ++ yesLeaf), [true], 0), []) = false := by decide +kernel
example : verify (([(false, 2)], [true], 0), []) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.MinimumSufficientReasonDecisionTreesMemNP
